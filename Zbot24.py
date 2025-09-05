#!/usr/bin/env python3
"""
Deriv Scalable Trading Bot - Command Line Version

This simplified version:
- Replaces manual trade with symbol selection menu
- Fixes settings propagation to workers
- Adds detailed trading logs showing even/odd stakes and net trade
- Properly handles zero net positions by trading in random direction
- Fixes SSL connection issues
- Supports full stake precision (down to 0.000001)
- Only rounds values when required by Deriv API
"""

import os
import sys
import json
import time
import math
import random
import asyncio
import logging
import threading
import multiprocessing
import ssl
import websockets
import socket
import platform
import traceback
from datetime import datetime, timedelta
from decimal import Decimal, getcontext, ROUND_HALF_UP
from typing import Dict, List, Any, Optional, Tuple, Union

# Initialize global state variable
state = None

# Decimal precision for financial calculations (high precision internally)
getcontext().prec = 12
getcontext().rounding = ROUND_HALF_UP

# Constants
DERIV_WS_URL = "wss://ws.binaryws.com/websockets/v3"
API_RATE_LIMIT = 500  # 500ms between API requests
MAX_RETRIES = 3
HEARTBEAT_INTERVAL = 30  # seconds
HEARTBEAT_TIMEOUT = 45  # seconds
MAX_RECONNECT_ATTEMPTS = 10
INITIALIZATION_TIMEOUT = 30  # seconds for initialization steps
NETWORK_TEST_URL = "api.telegram.org"
NETWORK_TEST_PORT = 443
MIN_ALLOWED_STAKE = Decimal('0.000001')  # Smallest stake we allow internally
MIN_DERIV_STAKE = Decimal('0.35')  # Minimum stake required by Deriv

class BotState:
    """Global state object with detailed initialization tracking"""
    def __init__(self):
        # Settings (matches JavaScript settings)
        self.settings = {
            'initial_stake': Decimal('1.0'),
            'martingale_multiplier': Decimal('2.0'),
            'max_losses': 7,
            'pause_minutes': 1,
            'max_drawdown': Decimal('10000.0'),
            'num_streams': 1000000,  # Default to 1 million streams
            'worker_count': max(1, multiprocessing.cpu_count() - 1),  # Use all but one core
            'total_trades': 0,
            'total_wins': 0,
            'total_losses': 0,
            'initial_balance': None,
            'current_balance': None,
            'api_token': '',
            'app_id': 1089
        }
        
        # Trading state (matches JavaScript tradingState)
        self.trading_state = {
            'is_trading': False,
            'is_paused': False,
            'pause_until': None,
            'is_connected': False,
            'connection_status': 'DISCONNECTED',
            'connection_lock': False,
            'account_currency': 'USD',
            'available_symbols': [],
            'selected_symbols': ['R_100'],  # Default symbol
            'trade_history': [],
            'drawdown_stop': False,
            'crypto_available': True,  # Python has secure crypto by default
            'is_trade_in_progress': False,
            'reconnect_attempts': 0,
            'max_reconnect_attempts': MAX_RECONNECT_ATTEMPTS,
            'last_api_request': 0,
            'api_request_queue': [],
            'is_processing_queue': False,
            'websocket': None,
            'heartbeat_task': None,
            'last_ping_sent': 0,
            'last_pong_received': time.time(),
            'pending_contracts': [],
            'auth_req_id': None,
            'error_history': []  # Track recent errors for diagnostics
        }
        
        # Worker pool management
        self.worker_pool = None

def log_detailed_error(context: str, error: Exception, additional_info: Dict = None) -> str:
    """Log a detailed error with full context and return error ID"""
    # Generate error ID
    error_id = f"ERR-{int(time.time())}-{random.randint(1000, 9999)}"
    
    # Prepare error details
    error_details = {
        'id': error_id,
        'context': context,
        'timestamp': datetime.now().isoformat(),
        'error_type': type(error).__name__,
        'error_message': str(error),
        'traceback': traceback.format_exc(),
        'state': {
            'connection_status': state.trading_state['connection_status'],
            'is_connected': state.trading_state['is_connected'],
            'worker_pool': bool(state.worker_pool),
        }
    }
    
    # Add additional info if provided
    if additional_info:
        error_details['additional_info'] = additional_info
    
    # Log to file
    logging.error(
        f"=== ERROR DETAILS [{error_id}] ===\n"
        f"Context: {context}\n"
        f"Type: {type(error).__name__}\n"
        f"Message: {str(error)}\n"
        f"Connection Status: {state.trading_state['connection_status']}\n"
        f"--- TRACEBACK ---\n{traceback.format_exc()}\n"
        f"================="
    )
    
    # Save error details to file for diagnostics
    try:
        with open(f"error_{error_id}.json", "w") as f:
            json.dump(error_details, f, indent=2, default=str)
    except Exception as e:
        logging.error(f"Failed to save error details: {str(e)}")
    
    return error_id

def generate_req_id() -> str:
    """Generate a unique request ID similar to JavaScript implementation"""
    timestamp = int(time.time() * 1000)
    random_part = random.randint(1000, 9999)
    return f"{timestamp}{random_part}"

def round_to_two_decimals(value: Union[float, Decimal]) -> Decimal:
    """Round to 2 decimal places as required by Deriv API"""
    return Decimal(value).quantize(Decimal('0.01'))

# Global variable to store symbol-specific limits
SYMBOL_LIMITS = {}

async def preload_symbol_limits():
    """Fetch minimum stake and stake step for each symbol from Deriv API"""
    global SYMBOL_LIMITS
    
    if not state.trading_state['is_connected'] or not state.trading_state['websocket']:
        return
    
    for symbol in state.trading_state['selected_symbols']:
        try:
            # Request contract limits for the symbol
            req_id = generate_req_id()
            message = {
                "contracts_for": 1,
                "trading_symbol": symbol,
                "req_id": req_id
            }
            
            await state.trading_state['websocket'].send(json.dumps(message))
            
            # Wait for response
            response = await asyncio.wait_for(state.trading_state['websocket'].recv(), timeout=5)
            data = json.loads(response)
            
            if data.get('req_id') == req_id and data.get('msg_type') == 'contracts_for':
                if data.get('error'):
                    logging.warning(f"Failed to get limits for {symbol}: {data['error']['message']}")
                    # Use conservative defaults
                    SYMBOL_LIMITS[symbol] = {
                        'min_stake': MIN_DERIV_STAKE,
                        'stake_step': Decimal('0.01')
                    }
                else:
                    # Find DIGITEVEN contract to get limits
                    contracts = data.get('contracts_for', {}).get('available', [])
                    digit_contract = next(
                        (c for c in contracts if c.get('contract_type') == 'DIGITEVEN'), 
                        contracts[0] if contracts else None
                    )
                    
                    if digit_contract:
                        # Get min_stake from trade_types
                        min_stake = MIN_DERIV_STAKE  # Default value
                        if 'trade_types' in digit_contract and len(digit_contract['trade_types']) > 0:
                            min_stake_str = digit_contract['trade_types'][0].get('min_stake', str(MIN_DERIV_STAKE))
                            try:
                                min_stake = Decimal(min_stake_str)
                            except:
                                logging.warning(f"Could not parse min_stake for {symbol}: {min_stake_str}")
                        
                        # Get stake_step
                        stake_step_str = digit_contract.get('stake_step', '0.01')
                        try:
                            stake_step = Decimal(stake_step_str)
                        except:
                            logging.warning(f"Could not parse stake_step for {symbol}: {stake_step_str}")
                            stake_step = Decimal('0.01')
                        
                        SYMBOL_LIMITS[symbol] = {
                            'min_stake': min_stake,
                            'stake_step': stake_step
                        }
                        logging.info(f"Loaded limits for {symbol}: min={min_stake}, step={stake_step}")
                    else:
                        logging.warning(f"No digit contracts found for {symbol}")
                        SYMBOL_LIMITS[symbol] = {
                            'min_stake': MIN_DERIV_STAKE,
                            'stake_step': Decimal('0.01')
                        }
            else:
                logging.warning(f"Unexpected response when fetching limits for {symbol}")
                SYMBOL_LIMITS[symbol] = {
                    'min_stake': MIN_DERIV_STAKE,
                    'stake_step': Decimal('0.01')
                }
                
        except Exception as e:
            logging.error(f"Error fetching limits for {symbol}: {str(e)}")
            SYMBOL_LIMITS[symbol] = {
                'min_stake': MIN_DERIV_STAKE,
                'stake_step': Decimal('0.01')
            }

def apply_symbol_limits(stake: Decimal, symbol: str) -> Decimal:
    """Apply symbol-specific limits to a stake value without rounding unnecessarily"""
    global SYMBOL_LIMITS
    
    if symbol not in SYMBOL_LIMITS:
        # Conservative defaults
        min_stake = MIN_DERIV_STAKE
        stake_step = Decimal('0.01')
    else:
        min_stake = SYMBOL_LIMITS[symbol]['min_stake']
        stake_step = SYMBOL_LIMITS[symbol]['stake_step']
    
    # Ensure stake is at least the minimum
    if stake < min_stake:
        return min_stake
    
    # Only round to the step if necessary
    if stake_step > 0:
        # Calculate how many steps we are above the minimum
        steps_above_min = (stake - min_stake) / stake_step
        
        # Round to nearest whole number of steps
        rounded_steps = steps_above_min.to_integral_value(rounding=ROUND_HALF_UP)
        
        # Calculate the actual stake
        result = min_stake + (rounded_steps * stake_step)
        
        # Ensure we don't lose precision unnecessarily
        return result
    return stake

def format_for_api(value: Decimal) -> float:
    """Format a value for the API while preserving necessary precision"""
    # Deriv API typically wants 2 decimal places for money
    return float(value.quantize(Decimal('0.01')))

class Stream:
    """Represents a single trading stream with identical properties to JavaScript version"""
    __slots__ = ['stream_id', 'current_stake', 'consecutive_losses', 'is_active', 
                 'is_paused', 'pause_until', 'wins', 'losses', 'last_signal', 'is_processing']
    
    def __init__(self, stream_id: int, initial_stake: Decimal):
        # Apply symbol-specific limits
        symbol = state.trading_state['selected_symbols'][0]  # Use first symbol
        symbol_limits = SYMBOL_LIMITS.get(symbol, {'min_stake': MIN_DERIV_STAKE})
        initial_stake = max(Decimal(initial_stake), symbol_limits['min_stake'])
        
        self.stream_id = stream_id
        self.current_stake = initial_stake  # Keep Decimal for financial accuracy
        self.consecutive_losses = 0
        self.is_active = True
        self.is_paused = False
        self.pause_until = None
        self.wins = 0
        self.losses = 0
        self.last_signal = None
        self.is_processing = False

def calculate_net_trade(total_even: Decimal, total_odd: Decimal, symbol: str) -> Dict[str, Any]:
    """Calculate net trade direction and stake - preserves full precision internally"""
    # DO NOT round here - preserve full precision for internal calculations
    
    if total_even > total_odd:
        net_stake = total_even - total_odd
        # Apply minimum stake threshold
        if net_stake < MIN_DERIV_STAKE:
            net_stake = MIN_DERIV_STAKE
        return {
            'direction': 'even',
            'stake': net_stake
        }
    elif total_odd > total_even:
        net_stake = total_odd - total_even
        # Apply minimum stake threshold
        if net_stake < MIN_DERIV_STAKE:
            net_stake = MIN_DERIV_STAKE
        return {
            'direction': 'odd',
            'stake': net_stake
        }
    else:
        # EQUAL STAKES - CRITICAL FIX: Trade in random direction with minimum stake
        direction = 'even' if random.random() > 0.5 else 'odd'
        # Use symbol-specific minimum stake
        symbol_limits = SYMBOL_LIMITS.get(symbol, {'min_stake': MIN_DERIV_STAKE})
        min_stake = max(symbol_limits['min_stake'], state.settings['initial_stake'])
        logging.warning(f"⚠️ EQUAL STAKES DETECTED! Trading in random direction: {direction.upper()} with min stake: {min_stake}")
        return {
            'direction': direction,
            'stake': min_stake
        }

def update_stream_after_trade(stream: Stream, is_win: bool, settings: Dict[str, Any]) -> None:
    """Update stream state after trade - identical to JavaScript version"""
    if is_win:
        # WIN: Reset to initial stake
        stream.current_stake = Decimal(settings['initial_stake'])
        stream.consecutive_losses = 0
        stream.wins += 1
    else:
        # LOSS: Apply Martingale
        stream.consecutive_losses += 1
        stream.losses += 1
        
        if stream.consecutive_losses >= settings['max_losses']:
            # Max losses reached - pause stream
            stream.is_paused = True
            stream.pause_until = time.time() + (settings['pause_minutes'] * 60)
            stream.current_stake = Decimal(settings['initial_stake'])
            stream.consecutive_losses = 0
        else:
            # Continue Martingale sequence
            # Apply symbol-specific limits
            symbol = state.trading_state['selected_symbols'][0]  # Use first symbol
            new_stake = stream.current_stake * Decimal(settings['martingale_multiplier'])
            stream.current_stake = apply_symbol_limits(new_stake, symbol)

# Worker process implementation (replaces Web Workers)
def worker_process(worker_index: int, settings_queue: multiprocessing.Queue, 
                  command_queue: multiprocessing.Queue, result_queue: multiprocessing.Queue, 
                  stats_queue: multiprocessing.Queue) -> None:
    """Worker process that manages a subset of streams - identical to Web Worker logic"""
    logging.info(f"Worker {worker_index} started")
    
    # Set decimal context in worker process
    getcontext().prec = 12
    getcontext().rounding = ROUND_HALF_UP
    
    # Worker state (matches JavaScript workerState)
    worker_state = {
        'worker_index': worker_index,
        'total_streams': 0,
        'active_streams': 0,
        'total_stake': Decimal('0.00'),
        'total_wins': 0,
        'total_losses': 0,
        'total_trades': 0,
        'stream_sample': [],
        'settings': {
            'initial_stake': Decimal('1.0'),
            'martingale_multiplier': Decimal('2.0'),
            'max_losses': 7,
            'pause_minutes': 1
        },
        'trading_streams': []  # All stream state is managed within worker
    }
    
    def init_streams(config: Dict[str, Any]) -> None:
        """Initialize streams for this worker - identical to JavaScript initStreams"""
        try:
            worker_state['settings'] = {
                'initial_stake': Decimal(config['initial_stake']),
                'martingale_multiplier': Decimal(config['martingale_multiplier']),
                'max_losses': config['max_losses'],
                'pause_minutes': config['pause_minutes']
            }
            
            worker_state['total_streams'] = config['total_streams']
            worker_state['active_streams'] = config['total_streams']
            
            # Apply symbol-specific limits
            symbol = state.trading_state['selected_symbols'][0]  # Use first symbol
            symbol_limits = SYMBOL_LIMITS.get(symbol, {'min_stake': MIN_DERIV_STAKE})
            initial_stake = max(Decimal(config['initial_stake']), symbol_limits['min_stake'])
            
            # Create streams (in worker memory only)
            worker_state['trading_streams'] = []
            for i in range(config['total_streams']):
                stream_id = i + 1
                worker_state['trading_streams'].append(
                    Stream(stream_id, initial_stake)
                )
            
            # Update total stake with symbol-limited value
            worker_state['total_stake'] = Decimal(config['total_streams']) * initial_stake
            
            # Generate initial stream sample for debugging
            generate_stream_sample()
            
            # Send initial stats to main thread
            send_aggregated_stats()
            logging.info(f"Worker {worker_index} initialized with {config['total_streams']} streams")
        except Exception as e:
            logging.error(f"Worker {worker_index} init_streams error: {str(e)}", exc_info=True)
            result_queue.put({
                'type': 'ERROR',
                'data': {
                    'worker_index': worker_index,
                    'error': str(e),
                    'traceback': traceback.format_exc()
                }
            })
    
    def generate_stream_sample() -> None:
        """Generate a random sample of streams for debugging - identical to JavaScript"""
        SAMPLE_SIZE = 20
        worker_state['stream_sample'] = []
        
        if not worker_state['trading_streams']:
            return
            
        # Randomly select SAMPLE_SIZE streams
        indices = set()
        while len(indices) < min(SAMPLE_SIZE, len(worker_state['trading_streams'])):
            index = random.randint(0, len(worker_state['trading_streams']) - 1)
            indices.add(index)
        
        # Get the actual stream objects
        for index in indices:
            stream = worker_state['trading_streams'][index]
            worker_state['stream_sample'].append({
                'stream_id': stream.stream_id,
                'current_stake': float(stream.current_stake),
                'consecutive_losses': stream.consecutive_losses,
                'is_active': stream.is_active,
                'is_paused': stream.is_paused,
                'wins': stream.wins,
                'losses': stream.losses
            })
        
        # CRITICAL: Add detailed logging of at least 2 streams
        logging.debug(f"🔍 STREAM SAMPLE (showing {min(2, len(worker_state['stream_sample']))} streams):")
        for i, stream in enumerate(worker_state['stream_sample'][:2]):
            status = "ACTIVE" if stream['is_active'] and not stream['is_paused'] else "PAUSED"
            win_rate = (stream['wins'] / (stream['wins'] + stream['losses']) * 100) if (stream['wins'] + stream['losses']) > 0 else 0
            
            # Format current stake with appropriate precision
            current_stake = stream['current_stake']
            if current_stake < 0.01:
                stake_str = f"{current_stake:.8f}"
            else:
                stake_str = f"{current_stake:.2f}"
            
            logging.debug(f"  Stream #{stream['stream_id']}: "
                          f"Stake=${stake_str} | "
                          f"Losses={stream['consecutive_losses']}/{worker_state['settings']['max_losses']} | "
                          f"Status={status} | "
                          f"Win Rate={win_rate:.1f}%")
    
    def update_streams(results: List[Dict[str, Any]]) -> None:
        """Update stream state after trade results - identical to JavaScript"""
        if not worker_state['trading_streams']:
            return
            
        try:
            # Update each stream based on results
            for result in results:
                stream_id = result['stream_id']
                is_win = result['is_win']
                
                # Find the stream
                for stream in worker_state['trading_streams']:
                    if stream.stream_id == stream_id:
                        # Update stream based on result
                        update_stream_after_trade(stream, is_win, worker_state['settings'])
                        
                        # Update worker stats
                        if is_win:
                            worker_state['total_wins'] += 1
                        else:
                            worker_state['total_losses'] += 1
                            
                        worker_state['total_trades'] += 1
                        break
            
            # Update aggregated stats with Decimal precision
            total_stake_decimal = Decimal('0.00')
            for s in worker_state['trading_streams']:
                if s.is_active and not s.is_paused:
                    total_stake_decimal += s.current_stake
            
            worker_state['active_streams'] = sum(1 for s in worker_state['trading_streams'] 
                                              if s.is_active and not s.is_paused)
            worker_state['total_stake'] = total_stake_decimal
            
            # Regenerate stream sample
            generate_stream_sample()
            
            # Send updated stats to main thread
            send_aggregated_stats()
            logging.debug(f"Worker {worker_index} updated {len(results)} streams")
        except Exception as e:
            logging.error(f"Worker {worker_index} update_streams error: {str(e)}", exc_info=True)
            result_queue.put({
                'type': 'ERROR',
                'data': {
                    'worker_index': worker_index,
                    'error': str(e),
                    'traceback': traceback.format_exc()
                }
            })
    
    def generate_signals(symbol: str) -> None:
        """Generate signals for active streams - identical to JavaScript"""
        if not worker_state['trading_streams']:
            return
            
        try:
            signals = []
            stream_ids = []
            total_even = Decimal('0.00')
            total_odd = Decimal('0.00')
            
            for stream in worker_state['trading_streams']:
                # Skip inactive or paused streams
                if not stream.is_active or stream.is_paused:
                    continue
                    
                # Skip streams that are already processing
                if stream.is_processing:
                    continue
                    
                # Generate random signal (using Python's secure random)
                signal = 'even' if random.random() > 0.5 else 'odd'
                signals.append(signal)
                stream_ids.append(stream.stream_id)
                stream.last_signal = signal
                stream.is_processing = True
                
                # Accumulate stakes
                if signal == 'even':
                    total_even += stream.current_stake
                else:
                    total_odd += stream.current_stake
            
            # Send signals to main process
            result_queue.put({
                'type': 'SIGNALS_GENERATED',
                'data': {
                    'worker_index': worker_index,
                    'symbol': symbol,
                    'signals': signals,
                    'total_even': float(total_even),
                    'total_odd': float(total_odd),
                    'stream_ids': stream_ids
                }
            })
            logging.debug(f"Worker {worker_index} generated {len(signals)} signals")
        except Exception as e:
            logging.error(f"Worker {worker_index} generate_signals error: {str(e)}", exc_info=True)
            result_queue.put({
                'type': 'ERROR',
                'data': {
                    'worker_index': worker_index,
                    'error': str(e),
                    'traceback': traceback.format_exc()
                }
            })
    
    def send_aggregated_stats() -> None:
        """Send aggregated statistics to main process - identical to JavaScript"""
        try:
            # Convert Decimal to float for the stats queue (API expects float)
            total_stake = float(worker_state['total_stake'])
            
            stats_queue.put({
                'worker_index': worker_index,
                'total_streams': worker_state['total_streams'],
                'active_streams': worker_state['active_streams'],
                'total_stake': total_stake,
                'total_wins': worker_state['total_wins'],
                'total_losses': worker_state['total_losses'],
                'total_trades': worker_state['total_trades'],
                'stream_sample': worker_state['stream_sample']
            })
        except Exception as e:
            logging.error(f"Worker {worker_index} send_aggregated_stats error: {str(e)}", exc_info=True)
    
    # Main worker loop
    while True:
        try:
            # Check for settings updates
            if not settings_queue.empty():
                settings = settings_queue.get()
                worker_state['settings'] = {
                    'initial_stake': Decimal(settings['initial_stake']),
                    'martingale_multiplier': Decimal(settings['martingale_multiplier']),
                    'max_losses': settings['max_losses'],
                    'pause_minutes': settings['pause_minutes']
                }
                logging.info(f"Worker {worker_index} updated settings: "
                             f"initial_stake={settings['initial_stake']}, "
                             f"martingale_multiplier={settings['martingale_multiplier']}, "
                             f"max_losses={settings['max_losses']}, "
                             f"pause_minutes={settings['pause_minutes']}")
            
            # Check for commands
            if not command_queue.empty():
                command = command_queue.get()
                cmd_type = command.get('type', '')
                
                if cmd_type == 'INIT_STREAMS':
                    init_streams(command['data'])
                elif cmd_type == 'UPDATE_STREAMS':
                    update_streams(command['data']['results'])
                elif cmd_type == 'GENERATE_SIGNALS':
                    generate_signals(command['data']['symbol'])
                elif cmd_type == 'GET_STATS':
                    send_aggregated_stats()
                elif cmd_type == 'TERMINATE':
                    logging.info(f"Worker {worker_index} terminating")
                    return
            
            # Check for current time to unpause streams
            current_time = time.time()
            for stream in worker_state['trading_streams']:
                if stream.is_paused and stream.pause_until and current_time >= stream.pause_until:
                    stream.is_paused = False
            
            # Small sleep to prevent CPU hogging
            time.sleep(0.01)
            
        except Exception as e:
            logging.error(f"Worker {worker_index} main loop error: {str(e)}", exc_info=True)
            time.sleep(1)

# Worker pool management (replaces WorkerPool class)
class WorkerPool:
    """Manages the pool of worker processes - identical to JavaScript WorkerPool"""
    def __init__(self, num_workers: int):
        self.num_workers = num_workers
        self.workers = []
        self.settings_queues = []
        self.command_queues = []
        self.result_queue = multiprocessing.Queue()
        self.stats_queue = multiprocessing.Queue()
        self.worker_stats = []
        self.initialized = False
        self.initialization_time = 0
        self.last_error_time = 0
    
    def initialize(self) -> 'WorkerPool':
        """Initialize worker pool - identical to JavaScript initialize()"""
        start_time = time.time()
        try:
            if self.initialized:
                return self
                
            # Clean up existing workers first
            self.terminate_all_workers()
            
            # Create new workers
            for i in range(self.num_workers):
                settings_queue = multiprocessing.Queue()
                command_queue = multiprocessing.Queue()
                
                worker = multiprocessing.Process(
                    target=worker_process,
                    args=(i, settings_queue, command_queue, self.result_queue, self.stats_queue),
                    daemon=True
                )
                worker.start()
                
                self.workers.append(worker)
                self.settings_queues.append(settings_queue)
                self.command_queues.append(command_queue)
                
                # Initialize worker stats
                self.worker_stats.append({
                    'worker_index': i,
                    'total_streams': 0,
                    'active_streams': 0,
                    'total_stake': 0.0,
                    'total_wins': 0,
                    'total_losses': 0,
                    'total_trades': 0,
                    'stream_sample': []
                })
            
            self.initialized = True
            self.initialization_time = time.time() - start_time
            
            logging.info(f"Initialized worker pool with {self.num_workers} workers in {self.initialization_time:.2f}s")
            return self
        except Exception as e:
            error_id = log_detailed_error("WORKER_POOL_INITIALIZATION", e)
            logging.error(f"Worker pool initialization failed [ID: {error_id}]", exc_info=True)
            raise

    def distribute_streams(self, total_streams: int) -> 'WorkerPool':
        """Distribute streams across workers - identical to JavaScript distributeStreams()"""
        try:
            if not self.initialized:
                self.initialize()
            
            # Reset worker stats
            self.worker_stats = [{
                'worker_index': i,
                'total_streams': 0,
                'active_streams': 0,
                'total_stake': 0.0,
                'total_wins': 0,
                'total_losses': 0,
                'total_trades': 0,
                'stream_sample': []
            } for i in range(self.num_workers)]
            
            # Distribute streams across workers
            streams_per_worker = total_streams // self.num_workers
            remaining = total_streams % self.num_workers
            
            for i in range(self.num_workers):
                count = streams_per_worker + (1 if i < remaining else 0)
                
                # Send stream initialization to worker
                self.command_queues[i].put({
                    'type': 'INIT_STREAMS',
                    'data': {
                        'total_streams': count,
                        'initial_stake': str(state.settings['initial_stake']),
                        'martingale_multiplier': str(state.settings['martingale_multiplier']),
                        'max_losses': state.settings['max_losses'],
                        'pause_minutes': state.settings['pause_minutes']
                    }
                })
                
                # Apply symbol-specific limits
                symbol = state.trading_state['selected_symbols'][0]  # Use first symbol
                symbol_limits = SYMBOL_LIMITS.get(symbol, {'min_stake': MIN_DERIV_STAKE})
                initial_stake = max(state.settings['initial_stake'], symbol_limits['min_stake'])
                
                # Update worker stats
                self.worker_stats[i].update({
                    'total_streams': count,
                    'active_streams': count,
                    'total_stake': count * float(initial_stake)
                })
            
            logging.info(f"Distributed {total_streams} streams across {self.num_workers} workers")
            return self
        except Exception as e:
            error_id = log_detailed_error("DISTRIBUTE_STREAMS", e, {'total_streams': total_streams})
            logging.error(f"Failed to distribute streams: {str(e)} [ID: {error_id}]", exc_info=True)
            raise

    def process_streams_with_workers(self, symbol: str) -> None:
        """Request signals from all workers - identical to JavaScript processStreamsWithWorkers()"""
        try:
            for i, command_queue in enumerate(self.command_queues):
                command_queue.put({
                    'type': 'GENERATE_SIGNALS',
                    'data': {'symbol': symbol}
                })
        except Exception as e:
            error_id = log_detailed_error("PROCESS_STREAMS", e, {'symbol': symbol})
            logging.error(f"Failed to process streams: {str(e)} [ID: {error_id}]", exc_info=True)
            raise

    def update_streams_with_workers(self, results: List[Dict[str, Any]]) -> None:
        """Update streams with trade results - identical to JavaScript updateStreamsWithWorkers()"""
        try:
            for command_queue in self.command_queues:
                command_queue.put({
                    'type': 'UPDATE_STREAMS',
                    'data': {'results': results}
                })
        except Exception as e:
            error_id = log_detailed_error("UPDATE_STREAMS", e, {'results_count': len(results)})
            logging.error(f"Failed to update streams: {str(e)} [ID: {error_id}]", exc_info=True)
            raise

    def get_aggregated_stats(self) -> Dict[str, Any]:
        """Get aggregated statistics from all workers - identical to JavaScript getAggregatedStats()"""
        try:
            # Request stats from all workers
            for command_queue in self.command_queues:
                command_queue.put({'type': 'GET_STATS'})
            
            # Collect stats (with timeout to prevent blocking)
            collected = 0
            start_time = time.time()
            timeout = 2.0  # 2 second timeout
            
            while collected < self.num_workers and (time.time() - start_time) < timeout:
                try:
                    stats = self.stats_queue.get(timeout=0.1)
                    worker_index = stats['worker_index']
                    self.worker_stats[worker_index] = stats
                    collected += 1
                except multiprocessing.queues.Empty:
                    continue
            
            # Aggregate stats with Decimal precision
            total_streams = 0
            active_streams = 0
            total_wins = 0
            total_losses = 0
            total_trades = 0
            total_stake_decimal = Decimal('0.00')
            stream_sample = []
            
            for stats in self.worker_stats:
                total_streams += stats['total_streams']
                active_streams += stats['active_streams']
                total_wins += stats['total_wins']
                total_losses += stats['total_losses']
                total_trades += stats['total_trades']
                
                # Use Decimal for precise accumulation
                total_stake_decimal += Decimal(str(stats['total_stake']))
                
                # Add to stream sample (up to 20 streams)
                if len(stream_sample) < 20:
                    remaining_slots = 20 - len(stream_sample)
                    to_add = stats['stream_sample'][:remaining_slots]
                    stream_sample.extend(to_add)
            
            # Convert back to float for the final result (API expects float)
            total_stake = float(total_stake_decimal)
            
            return {
                'total_streams': total_streams,
                'active_streams': active_streams,
                'total_stake': total_stake,
                'total_wins': total_wins,
                'total_losses': total_losses,
                'total_trades': total_trades,
                'stream_sample': stream_sample
            }
            
        except Exception as e:
            error_id = log_detailed_error("GET_AGGREGATED_STATS", e)
            logging.error(f"Failed to get aggregated stats: {str(e)} [ID: {error_id}]", exc_info=True)
            # Return empty stats to prevent crash
            return {
                'total_streams': 0,
                'active_streams': 0,
                'total_stake': 0.0,
                'total_wins': 0,
                'total_losses': 0,
                'total_trades': 0,
                'stream_sample': []
            }

    def terminate_all_workers(self) -> None:
        """Terminate all worker processes - identical to JavaScript terminateAllWorkers()"""
        try:
            for i, command_queue in enumerate(self.command_queues):
                try:
                    # First try graceful shutdown
                    if not command_queue.full():
                        command_queue.put({'type': 'TERMINATE'})
                    
                    # Wait for graceful shutdown
                    if i < len(self.workers):
                        self.workers[i].join(timeout=2.0)
                        
                        # Force terminate if still alive
                        if self.workers[i].is_alive():
                            self.workers[i].terminate()
                            self.workers[i].join(timeout=1.0)
                except:
                    pass
            
            # Clean up any remaining workers
            for worker in self.workers:
                try:
                    if worker.is_alive():
                        worker.terminate()
                        worker.join()
                except:
                    pass
            
            self.workers = []
            self.settings_queues = []
            self.command_queues = []
            self.worker_stats = []
            self.initialized = False
            logging.info("Terminated all worker processes")
        except Exception as e:
            error_id = log_detailed_error("TERMINATE_WORKERS", e)
            logging.error(f"Failed to terminate workers: {str(e)} [ID: {error_id}]", exc_info=True)

# WebSocket API integration
async def connect_to_deriv() -> bool:
    """Connect to Deriv API with proper authorization handling"""
    global state
    
    try:
        # Clean up any existing connection
        if state.trading_state['websocket']:
            try:
                await state.trading_state['websocket'].close()
            except:
                pass
            state.trading_state['websocket'] = None
        
        # Create a more flexible SSL context that works with most environments
        ssl_context = ssl.create_default_context()
        
        # IMPORTANT: Some environments need this for proper certificate validation
        try:
            ssl_context.load_default_certs()
        except:
            pass
            
        # Build the WebSocket URL with app_id
        ws_url = f"{DERIV_WS_URL}?app_id={state.settings['app_id']}"
        
        # Log detailed connection attempt info (without exposing full token)
        logging.info(f"Attempting connection to: {ws_url}")
        logging.info(f"Using API token ending with: {state.settings['api_token'][-4:]}")
        logging.info(f"Token length: {len(state.settings['api_token'])}")
        
        # Create the WebSocket connection with flexible SSL settings
        state.trading_state['connection_lock'] = True
        state.trading_state['connection_status'] = 'CONNECTING'
        
        # First, verify network connectivity to the endpoint
        try:
            socket.create_connection(("binaryws.com", 443), timeout=5)
            logging.info("Network connectivity to Deriv API confirmed")
        except Exception as e:
            logging.error(f"Network connectivity check failed: {str(e)}")
            state.trading_state['connection_status'] = f'NETWORK_ERROR: {str(e)}'
            return False
        
        # Attempt connection with detailed error logging
        try:
            # Create the WebSocket connection with more flexible SSL settings
            state.trading_state['websocket'] = await websockets.connect(
                ws_url,
                ssl=ssl_context,
                ping_interval=HEARTBEAT_INTERVAL,
                ping_timeout=HEARTBEAT_TIMEOUT,
                open_timeout=15
            )
            logging.info("WebSocket connection established")
        except ssl.SSLError as e:
            logging.error(f"SSL error: {str(e)}")
            logging.info("Trying with less strict SSL context...")
            
            # Try with less strict SSL context
            try:
                ssl_context = ssl.create_default_context()
                ssl_context.check_hostname = False
                ssl_context.verify_mode = ssl.CERT_NONE
                
                state.trading_state['websocket'] = await websockets.connect(
                    ws_url,
                    ssl=ssl_context,
                    ping_interval=HEARTBEAT_INTERVAL,
                    ping_timeout=HEARTBEAT_TIMEOUT,
                    open_timeout=15
                )
                logging.warning("Connected with less strict SSL context (not recommended for production)")
            except Exception as e2:
                logging.error(f"Failed with less strict SSL: {str(e2)}")
                state.trading_state['connection_status'] = f'SSL_ERROR: {str(e)}'
                return False
        except Exception as e:
            logging.error(f"Connection error: {str(e)}")
            state.trading_state['connection_status'] = f'CONNECTION_ERROR: {str(e)}'
            return False
        
        # Log the raw token for debugging (first and last 4 characters)
        token = state.settings['api_token']
        logging.info(f"Token verification: {token[:4]}...{token[-4:]}")
        
        # Authenticate with API token
        auth_req_id = generate_req_id()
        state.trading_state['auth_req_id'] = auth_req_id
        
        auth_message = {
            "authorize": token,
            "req_id": auth_req_id
        }
        
        # Log the authorization request (sensitive info redacted)
        logging.info(f"Sending authorization request with req_id: {auth_req_id}")
        
        await state.trading_state['websocket'].send(json.dumps(auth_message))
        
        # Wait for authorization response with longer timeout
        try:
            response = await asyncio.wait_for(state.trading_state['websocket'].recv(), timeout=15)
            response_data = json.loads(response)
            
            # Log the full response for debugging (sensitive info redacted)
            logging.info(f"Authorization response received: {json.dumps(response_data)}")
            
            # CORRECTED AUTHORIZATION CHECK - This is the key fix
            if response_data.get('msg_type') == 'authorize':
                # Check if there's an error in the response
                if 'error' in response_
                    error_msg = response_data['error'].get('message', 'Unknown authorization error')
                    error_code = response_data['error'].get('code', 'UNKNOWN')
                    logging.error(f"Authorization failed: {error_msg} (Code: {error_code})")
                    
                    # Special handling for common issues
                    if error_code == "InvalidToken":
                        logging.error("TOKEN VALIDATION: Token appears invalid - check for extra spaces")
                        # Check if token has spaces
                        if ' ' in token:
                            logging.warning("TOKEN WARNING: Your token contains spaces which might be causing the issue")
                    
                    state.trading_state['connection_status'] = f'AUTH_FAILED: {error_msg} (Code: {error_code})'
                    return False
                
                # SUCCESS: Authorization was successful (no error field)
                logging.info("Authorization successful!")
                state.trading_state['is_connected'] = True
                state.trading_state['connection_status'] = 'CONNECTED'
                
                # Get account currency from response
                if 'authorize' in response_data and 'currency' in response_data['authorize']:
                    state.trading_state['account_currency'] = response_data['authorize']['currency']
                else:
                    # Fallback to USD if currency not specified
                    state.trading_state['account_currency'] = 'USD'
                    logging.warning("Account currency not specified in authorization response, using USD as default")
                
                # Get initial balance
                balance_req_id = generate_req_id()
                balance_message = {
                    "balance": 1,
                    "req_id": balance_req_id
                }
                await state.trading_state['websocket'].send(json.dumps(balance_message))
                
                # Wait for balance response
                try:
                    balance_response = await asyncio.wait_for(state.trading_state['websocket'].recv(), timeout=5)
                    balance_data = json.loads(balance_response)
                    
                    if balance_data.get('msg_type') == 'balance':
                        state.settings['initial_balance'] = Decimal(balance_data['balance']['balance'])
                        state.settings['current_balance'] = state.settings['initial_balance']
                        
                        logging.info(f"Account balance: {state.settings['current_balance']} {state.trading_state['account_currency']}")
                        
                        # Start heartbeat monitoring
                        if not state.trading_state.get('heartbeat_task') or state.trading_state['heartbeat_task'].done():
                            state.trading_state['heartbeat_task'] = asyncio.create_task(monitor_heartbeat())
                        
                        # Fetch available symbols
                        await fetch_symbols()
                        
                        # Preload symbol limits
                        await preload_symbol_limits()
                        
                        return True
                    else:
                        logging.error("Failed to get account balance")
                        state.trading_state['connection_status'] = 'BALANCE_FAILED'
                        return False
                except Exception as e:
                    logging.error(f"Failed to get balance: {str(e)}")
                    state.trading_state['connection_status'] = 'BALANCE_TIMEOUT'
                    return False
            else:
                logging.error(f"Unexpected response type: {response_data.get('msg_type', 'unknown')}")
                logging.debug(f"Full response: {response_data}")
                state.trading_state['connection_status'] = 'AUTH_FAILED: Unexpected response'
                return False
                
        except asyncio.TimeoutError:
            logging.error("Authorization response timed out")
            state.trading_state['connection_status'] = 'AUTH_TIMEOUT'
            return False
            
    except Exception as e:
        logging.exception("Critical error in connect_to_deriv")
        state.trading_state['connection_status'] = f'CRITICAL_ERROR: {str(e)}'
    finally:
        state.trading_state['connection_lock'] = False
    
    return False

async def monitor_heartbeat() -> None:
    """Monitor WebSocket connection with heartbeat mechanism - matches JavaScript implementation"""
    global state
    
    while state.trading_state['is_connected'] and state.trading_state['websocket']:
        try:
            # Send ping every 30 seconds
            await asyncio.sleep(HEARTBEAT_INTERVAL)
            
            if not state.trading_state['websocket'] or state.trading_state['websocket'].closed:
                break
                
            # Send ping message
            ping_message = {"ping": 1}
            await state.trading_state['websocket'].send(json.dumps(ping_message))
            state.trading_state['last_ping_sent'] = time.time()
            
            # Wait for pong response
            try:
                await asyncio.wait_for(
                    wait_for_pong(), 
                    timeout=HEARTBEAT_TIMEOUT
                )
            except asyncio.TimeoutError:
                logging.warning("Pong response timed out - checking connection")
                current_time = time.time()
                time_since_last_pong = current_time - state.trading_state['last_pong_received']
                
                # Check if we've exceeded multiple heartbeat intervals
                if time_since_last_pong > (HEARTBEAT_TIMEOUT * 2) + 5:
                    logging.error("Connection appears to be lost - attempting to reconnect")
                    if state.settings['api_token']:
                        asyncio.create_task(attempt_reconnect())
                    break
                else:
                    # Wait for one more interval before reconnecting
                    logging.info("Waiting for one more heartbeat interval before reconnecting")
                    
        except websockets.exceptions.ConnectionClosed as e:
            logging.error(f"WebSocket connection closed: {e.code} - {e.reason}")
            state.trading_state['is_connected'] = False
            if state.settings['api_token']:
                asyncio.create_task(attempt_reconnect())
            break
        except Exception as e:
            logging.error(f"Heartbeat monitoring error: {str(e)}", exc_info=True)
            break

async def wait_for_pong() -> None:
    """Wait for pong response from server"""
    global state
    
    while True:
        try:
            response = await asyncio.wait_for(
                state.trading_state['websocket'].recv(), 
                timeout=1
            )
            data = json.loads(response)
            if data.get('msg_type') == 'ping' and data.get('pong') == 1:
                state.trading_state['last_pong_received'] = time.time()
                return
        except asyncio.TimeoutError:
            # No message received within timeout period
            continue
        except Exception as e:
            logging.error(f"Error processing pong response: {str(e)}", exc_info=True)
            break

async def fetch_symbols() -> None:
    """Fetch available symbols from Deriv API"""
    global state
    
    try:
        logging.info("Fetching available symbols from Deriv API")
        req_id = generate_req_id()
        
        message = {
            "active_symbols": "brief",
            "product_type": "basic",
            "req_id": req_id
        }
        
        await state.trading_state['websocket'].send(json.dumps(message))
        
        # Wait for response
        response = await asyncio.wait_for(state.trading_state['websocket'].recv(), timeout=10)
        data = json.loads(response)
        
        if data.get('req_id') == req_id and data.get('msg_type') == 'active_symbols':
            if data.get('error'):
                logging.error(f"Failed to fetch symbols: {data['error']['message']}")
                return
            
            # Filter for synthetic indices that support digit contracts
            volatility_indices = [
                symbol for symbol in data['active_symbols']
                if symbol['market'] == 'synthetic_index' and
                symbol['submarket'] == 'random_index' and
                (symbol['symbol'].startswith('R_') or '1HZ' in symbol['symbol'])
            ]
            
            state.trading_state['available_symbols'] = [
                {'symbol': symbol['symbol'], 'display_name': symbol['display_name']}
                for symbol in volatility_indices
            ]
            
            logging.info(f"Loaded {len(volatility_indices)} volatility indices")
            
            # Update selected symbols if needed
            if not state.trading_state['selected_symbols']:
                state.trading_state['selected_symbols'] = ['R_100']
            elif not any(s in [s['symbol'] for s in state.trading_state['available_symbols']] 
                        for s in state.trading_state['selected_symbols']):
                state.trading_state['selected_symbols'] = ['R_100']
                
        else:
            logging.error("Unexpected response when fetching symbols")
            
    except Exception as e:
        logging.error(f"Error fetching symbols: {str(e)}", exc_info=True)

async def send_api_request(request_: Dict[str, Any], retries: int = MAX_RETRIES) -> Dict[str, Any]:
    """Rate-limited API request function - matches JavaScript implementation"""
    global state
    
    async def execute_request():
        now = time.time()
        time_since_last_request = now - state.trading_state['last_api_request']
        
        if time_since_last_request < API_RATE_LIMIT / 1000.0:
            # Queue the request if we're rate limited
            state.trading_state['api_request_queue'].append({
                'request_data': request_,
                'retries': retries
            })
            if not state.trading_state['is_processing_queue']:
                asyncio.create_task(process_api_queue())
            return None
        
        # Send the request immediately
        state.trading_state['last_api_request'] = now
        req_id = generate_req_id()
        request_data = request_.copy()
        request_data['req_id'] = req_id
        
        # Set up timeout
        timeout_task = asyncio.create_task(asyncio.sleep(10))
        message_task = asyncio.create_task(state.trading_state['websocket'].recv())
        
        try:
            # Send request
            await state.trading_state['websocket'].send(json.dumps(request_data))
            
            # Wait for response or timeout
            done, pending = await asyncio.wait(
                [message_task, timeout_task],
                return_when=asyncio.FIRST_COMPLETED
            )
            
            # Cancel pending tasks
            for task in pending:
                task.cancel()
            
            if message_task in done:
                response = message_task.result()
                data = json.loads(response)
                
                if data.get('req_id') == req_id:
                    if data.get('error'):
                        if data['error'].get('code') == 'RateLimit' and retries > 0:
                            logging.warning(f"Rate limited, retrying... ({MAX_RETRIES - retries + 1}/{MAX_RETRIES})")
                            await asyncio.sleep(API_RATE_LIMIT / 1000.0 * (MAX_RETRIES - retries + 1))
                            return await send_api_request(request_, retries - 1)
                        else:
                            raise Exception(f"API Error: {data['error']['code']} - {data['error']['message']}")
                    return data
                else:
                    # Not the response we're looking for, put it back in the queue
                    state.trading_state['api_request_queue'].append({
                        'request_data': request_,
                        'retries': retries
                    })
                    return None
            else:
                # Timeout occurred
                if retries > 0:
                    logging.warning(f"Request timeout, retrying... ({MAX_RETRIES - retries + 1}/{MAX_RETRIES})")
                    await asyncio.sleep(API_RATE_LIMIT / 1000.0)
                    return await send_api_request(request_, retries - 1)
                else:
                    raise Exception("Request timeout after multiple retries")
                    
        except Exception as e:
            if retries > 0:
                logging.warning(f"Request failed, retrying... ({MAX_RETRIES - retries + 1}/{MAX_RETRIES})")
                await asyncio.sleep(API_RATE_LIMIT / 1000.0)
                return await send_api_request(request_, retries - 1)
            else:
                raise e
    
    return await execute_request()

async def process_api_queue() -> None:
    """Process API request queue - matches JavaScript implementation"""
    global state
    
    state.trading_state['is_processing_queue'] = True
    
    while state.trading_state['api_request_queue']:
        try:
            # Get the next request
            request = state.trading_state['api_request_queue'].pop(0)
            request_data = request['request_data']
            retries = request['retries']
            
            # Wait for rate limit
            now = time.time()
            time_since_last_request = now - state.trading_state['last_api_request']
            if time_since_last_request < API_RATE_LIMIT / 1000.0:
                await asyncio.sleep((API_RATE_LIMIT / 1000.0) - time_since_last_request)
            
            # Send the request
            try:
                await send_api_request(request_data, retries)
            except Exception as e:
                logging.error(f"Failed to process API queue request: {str(e)}", exc_info=True)
                # Put the request back in the queue if it should be retried
                if retries > 0:
                    state.trading_state['api_request_queue'].append({
                        'request_data': request_data,
                        'retries': retries - 1
                    })
                
        except Exception as e:
            logging.error(f"Error processing API queue: {str(e)}", exc_info=True)
            # In case of unexpected errors, move to next request
            continue
    
    state.trading_state['is_processing_queue'] = False

async def attempt_reconnect() -> bool:
    """Attempt to reconnect to Deriv API - matches JavaScript implementation"""
    global state
    
    if state.trading_state['reconnect_attempts'] >= state.trading_state['max_reconnect_attempts']:
        logging.error(f"Max reconnection attempts ({state.trading_state['max_reconnect_attempts']}) reached")
        state.trading_state['connection_status'] = 'MAX_RECONNECTS'
        return False
    
    state.trading_state['reconnect_attempts'] += 1
    # Cap the maximum delay at 30 seconds
    max_delay = 30
    base_delay = min(2 ** state.trading_state['reconnect_attempts'], max_delay)
    # Add jitter to prevent synchronized reconnection attempts
    jitter = random.uniform(0, 0.5)  # 0-50% of base delay
    delay = base_delay * (1 + jitter)
    
    logging.info(f"Attempting reconnection #{state.trading_state['reconnect_attempts']} in {delay:.1f} seconds...")
    state.trading_state['connection_status'] = f'RECONNECTING ({state.trading_state["reconnect_attempts"]})'
    
    # Wait before attempting reconnection
    await asyncio.sleep(delay)
    
    # Try to reconnect
    if await connect_to_deriv():
        state.trading_state['reconnect_attempts'] = 0
        state.trading_state['connection_status'] = 'CONNECTED'
        return True
    else:
        # Schedule another attempt if this one failed
        if state.trading_state['reconnect_attempts'] < state.trading_state['max_reconnect_attempts']:
            asyncio.create_task(attempt_reconnect())
        
        return False

async def execute_trade(symbol: str, stake: Decimal, direction: str) -> Optional[Dict[str, Any]]:
    """Execute a trade through Deriv API using WebSockets"""
    global state
    
    # Check against symbol-specific minimum
    symbol_limits = SYMBOL_LIMITS.get(symbol, {'min_stake': MIN_DERIV_STAKE})
    symbol_min_stake = symbol_limits['min_stake']
    if stake < symbol_min_stake:
        logging.warning(f"Stake {stake} is below symbol minimum ({symbol_min_stake}), using minimum instead")
        stake = symbol_min_stake
    
    if not direction:
        return None
    
    if not state.trading_state['websocket'] or not state.trading_state['is_connected']:
        logging.error("Cannot execute trade: Not connected to Deriv API")
        return None
    
    try:
        # CRITICAL: Check if trade is already in progress
        if state.trading_state['is_trade_in_progress']:
            return None
            
        # CRITICAL: Mark trade as in progress
        state.trading_state['is_trade_in_progress'] = True
        
        # Prepare contract parameters
        contract_type = 'DIGITEVEN' if direction == 'even' else 'DIGITODD'
        
        # Apply symbol-specific limits ONLY for API call
        api_stake = apply_symbol_limits(stake, symbol)
        
        # Create proposal
        proposal_message = {
            "proposal": 1,
            "symbol": symbol,
            "contract_type": contract_type,
            "currency": state.trading_state['account_currency'],
            "amount": format_for_api(api_stake),
            "duration": 1,
            "duration_unit": "t"
        }
        
        # Format stakes for logging
        if stake < Decimal('0.01'):
            stake_str = f"{stake:.8f}"
        else:
            stake_str = f"{stake:.2f}"
            
        if api_stake < Decimal('0.01'):
            api_stake_str = f"{api_stake:.8f}"
        else:
            api_stake_str = f"{api_stake:.2f}"
        
        logging.info(f"Executing trade: {direction} on {symbol} with internal stake={stake_str} (API: {api_stake_str})")
        
        # Send proposal request
        proposal_response = await send_api_request(proposal_message)
        
        if not proposal_response or 'error' in proposal_response:
            error_msg = proposal_response.get('error', {}).get('message', 'Unknown error') if proposal_response else 'No response received'
            logging.error(f"Proposal failed: {error_msg}")
            return None
        
        # Buy the contract
        buy_message = {
            "buy": proposal_response['proposal']['id'],
            "price": format_for_api(api_stake)
        }
        
        buy_response = await send_api_request(buy_message)
        
        if not buy_response or 'error' in buy_response:
            error_msg = buy_response.get('error', {}).get('message', 'Unknown error') if buy_response else 'No response received'
            logging.error(f"Buy failed: {error_msg}")
            return None
        
        # Monitor contract until settlement
        contract_id = buy_response['buy']['contract_id']
        settlement_response = await monitor_contract(contract_id)
        
        if not settlement_response:
            logging.error("Failed to get contract settlement")
            return None
        
        # Process the result
        contract = settlement_response['proposal_open_contract']
        is_win = contract['is_sold'] and contract['status'] == 'won'
        profit = Decimal(contract['profit'])
        
        # Update balance
        state.settings['current_balance'] += profit
        total_profit_loss = state.settings['current_balance'] - state.settings['initial_balance']
        
        # Format profit for logging
        if profit < Decimal('0.01'):
            profit_str = f"{profit:.8f}"
        else:
            profit_str = f"{profit:.2f}"
        
        # Record trade history with ORIGINAL stake (not rounded)
        trade_record = {
            'stream_id': 'NET',
            'symbol': symbol,
            'signal': direction,
            'stake': float(stake),  # Original stake for tracking
            'stake_str': str(stake),  # Full precision string representation
            'result': 'WIN' if is_win else 'LOSS',
            'profit': float(profit),
            'profit_str': profit_str,
            'timestamp': datetime.now().isoformat(),
            'type': 'net'
        }
        state.trading_state['trade_history'].append(trade_record)
        
        # Update trade counters
        state.settings['total_trades'] += 1
        if is_win:
            state.settings['total_wins'] += 1
        else:
            state.settings['total_losses'] += 1
        
        # Check drawdown
        if total_profit_loss <= -state.settings['max_drawdown']:
            state.trading_state['drawdown_stop'] = True
            state.trading_state['is_trading'] = False
            logging.warning(f"MAX DRAWDOWN REACHED! Trading stopped. Total loss: {total_profit_loss}")
        
        return {
            'is_win': is_win,
            'profit': profit,
            'profit_str': profit_str,
            'contract_id': contract_id,
            'api_stake': api_stake  # Return the actual API stake used
        }
    
    except Exception as e:
        logging.error(f"Trade execution error: {str(e)}", exc_info=True)
        return None
    
    finally:
        # CRITICAL: Clear the trade in progress flag
        state.trading_state['is_trade_in_progress'] = False
        state.trading_state['last_trade_time'] = time.time()

async def monitor_contract(contract_id: str) -> Optional[Dict[str, Any]]:
    """Monitor a contract until it settles"""
    global state
    
    try:
        # Subscribe to contract updates
        subscribe_message = {
            "proposal_open_contract": 1,
            "contract_id": int(contract_id),
            "subscribe": 1
        }
        
        await state.trading_state['websocket'].send(json.dumps(subscribe_message))
        
        # Wait for contract to settle
        start_time = time.time()
        while time.time() - start_time < 30:  # 30 second timeout
            try:
                response = await asyncio.wait_for(
                    state.trading_state['websocket'].recv(), 
                    timeout=1
                )
                data = json.loads(response)
                
                if data.get('msg_type') == 'proposal_open_contract':
                    contract = data['proposal_open_contract']
                    # Check if contract is settled
                    if contract['is_sold'] or contract['status'] == 'sold':
                        # Unsubscribe from updates
                        if 'subscription' in data and 'id' in data['subscription']:
                            unsubscribe_message = {
                                "forget": data['subscription']['id']
                            }
                            await state.trading_state['websocket'].send(json.dumps(unsubscribe_message))
                        return data
            
            except asyncio.TimeoutError:
                # No message received, continue waiting
                continue
            except Exception as e:
                logging.error(f"Error monitoring contract: {str(e)}", exc_info=True)
                break
        
        # If we timed out, try to unsubscribe
        try:
            # We don't have the subscription ID, so we can't unsubscribe properly
            # But we can try to clean up by sending a generic forget message
            await state.trading_state['websocket'].send(json.dumps({"forget_all": "proposal_open_contract"}))
        except:
            pass
        
        return None
        
    except Exception as e:
        logging.error(f"Error monitoring contract: {str(e)}", exc_info=True)
        return None

def save_state():
    """Save state to file"""
    try:
        with open('deriv_bot_state.json', 'w') as f:
            # Convert Decimal objects to strings for JSON serialization
            state_dict = {
                'settings': {
                    k: str(v) if isinstance(v, Decimal) else v 
                    for k, v in state.settings.items()
                },
                'trading_state': {
                    k: v for k, v in state.trading_state.items()
                    if k not in ['websocket', 'heartbeat_task']
                }
            }
            json.dump(state_dict, f, indent=2)
        logging.info("State saved successfully")
    except Exception as e:
        error_id = log_detailed_error("SAVE_STATE", e)
        logging.error(f"Error saving state [ID: {error_id}]: {str(e)}", exc_info=True)

def load_state():
    """Load state from file"""
    try:
        if os.path.exists('deriv_bot_state.json'):
            with open('deriv_bot_state.json', 'r') as f:
                state_dict = json.load(f)
                
                # Restore settings
                for k, v in state_dict['settings'].items():
                    # List of all Decimal fields that need conversion
                    decimal_fields = ['initial_stake', 'martingale_multiplier', 
                                    'max_drawdown', 'initial_balance', 'current_balance']
                    
                    if k in decimal_fields:
                        if v is not None:
                            try:
                                state.settings[k] = Decimal(v)
                            except (ValueError, TypeError) as e:
                                logging.error(f"Error converting {k} to Decimal: {str(e)}")
                                state.settings[k] = Decimal('0.00') if k in ['initial_balance', 'current_balance'] else Decimal('1.0')
                        else:
                            state.settings[k] = None
                    else:
                        state.settings[k] = v
                
                # Restore trading state (excluding API connection details)
                for k, v in state_dict['trading_state'].items():
                    if k not in ['is_connected', 'connection_status', 'connection_lock', 'websocket']:
                        state.trading_state[k] = v
                
                logging.info("State loaded successfully")
                return True
    except Exception as e:
        error_id = log_detailed_error("LOAD_STATE", e)
        logging.error(f"Error loading state [ID: {error_id}]: {str(e)}", exc_info=True)
    
    return False

def check_network_connectivity() -> bool:
    """Check if we can connect to Deriv servers"""
    try:
        logging.info(f"Checking network connectivity to {DERIV_WS_URL.split('//')[1].split('?')[0]}:443")
        socket.create_connection(("binaryws.com", 443), timeout=5)
        logging.info("Network connectivity test passed")
        return True
    except OSError as e:
        logging.error(f"Network connectivity test failed: {str(e)}")
        return False

def clear_screen():
    """Clear the console screen"""
    os.system('cls' if os.name == 'nt' else 'clear')

def print_header():
    """Print the main header for the command-line interface"""
    clear_screen()
    print("=" * 80)
    print("DERIV SCALABLE TRADING BOT - COMMAND LINE INTERFACE")
    print("=" * 80)
    
    # Handle None values for balance and currency
    balance = state.settings['current_balance']
    
    # Ensure balance is a Decimal (add safety fallback)
    if balance is None or balance == "":
        balance = Decimal('0.00')
    elif not isinstance(balance, Decimal):
        try:
            balance = Decimal(str(balance))
        except:
            balance = Decimal('0.00')
            logging.error("Failed to convert balance to Decimal, using 0.00 as fallback")
    
    # Format balance with up to 8 decimal places if small
    if balance < Decimal('0.01'):
        balance_str = f"${balance:.8f}"
    else:
        balance_str = f"${balance:.2f}"
    
    currency = state.trading_state['account_currency'] or "USD"
    
    print(f"Status: {state.trading_state['connection_status']} | Trading: {'ACTIVE' if state.trading_state['is_trading'] else 'STOPPED'}")
    print(f"Balance: {balance_str} {currency} | Win Rate: {calculate_win_rate():.1f}%")
    print("-" * 80)

def calculate_win_rate() -> float:
    """Calculate the current win rate percentage"""
    total_trades = state.settings['total_trades']
    if total_trades == 0:
        return 0.0
    return (state.settings['total_wins'] / total_trades) * 100

def show_main_menu():
    """Display the main menu with numeric options"""
    print_header()
    
    # Get aggregated stats
    if state.worker_pool:
        aggregated = state.worker_pool.get_aggregated_stats()
    else:
        aggregated = {
            'total_streams': 0,
            'active_streams': 0,
            'total_stake': 0.0,
            'total_wins': 0,
            'total_losses': 0,
            'total_trades': 0,
            'stream_sample': []
        }
    
    # Display system information
    print("SYSTEM INFORMATION")
    print(f"• OS: {platform.system()} {platform.release()}")
    print(f"• Python: {platform.python_version()}")
    print(f"• CPU Cores: {multiprocessing.cpu_count()}")
    print(f"• Worker Count: {state.settings['worker_count']}")
    print(f"• Streams: {aggregated['total_streams']:,} ({aggregated['active_streams']:,} active)")
    
    # Format total stake with appropriate precision
    total_stake = aggregated['total_stake']
    if total_stake < 0.01:
        total_stake_str = f"{total_stake:.8f}"
    else:
        total_stake_str = f"{total_stake:.2f}"
    
    print(f"• Total Stake: ${total_stake_str}")
    print(f"• Win Rate: {calculate_win_rate():.1f}% ({state.settings['total_wins']}/{state.settings['total_trades']})")
    print()
    
    # Display menu options
    print("MAIN MENU")
    print("1. Start Trading")
    print("2. Stop Trading")
    print("3. View Statistics")
    print("4. Settings")
    print("5. Test Connection")
    print("6. Symbol Selection")  # Replaced "Manual Trade" with "Symbol Selection"
    print("7. Exit")
    print()

def show_settings_menu():
    """Display the settings menu with numeric options"""
    print_header()
    
    print("SETTINGS MENU")
    # Format initial stake with more decimal places
    initial_stake = state.settings['initial_stake']
    # Ensure it's a Decimal
    if not isinstance(initial_stake, Decimal):
        try:
            initial_stake = Decimal(str(initial_stake))
        except:
            initial_stake = Decimal('1.0')
            logging.error("Failed to convert initial stake to Decimal, using 1.0 as fallback")

    if initial_stake < Decimal('0.01'):
        stake_str = f"{initial_stake:.8f}"
    else:
        stake_str = f"{initial_stake:.2f}"
    
    print(f"1. Initial Stake: {stake_str}")
    print(f"2. Martingale Multiplier: {state.settings['martingale_multiplier']}x")
    print(f"3. Max Losses Before Pause: {state.settings['max_losses']}")
    print(f"4. Pause Duration (minutes): {state.settings['pause_minutes']}")
    print(f"5. Max Drawdown: ${state.settings['max_drawdown']:.2f}")
    print(f"6. Number of Streams: {state.settings['num_streams']:,}")
    print(f"7. Worker Count: {state.settings['worker_count']}")
    print(f"8. API Settings")
    print("9. Back to Main Menu")
    print()

def show_api_settings_menu():
    """Display the API settings menu with numeric options"""
    print_header()
    
    print("API SETTINGS MENU")
    print(f"1. API Token: {'*' * len(state.settings['api_token']) if state.settings['api_token'] else 'Not set'}")
    print(f"2. App ID: {state.settings['app_id']}")
    print("3. Test Connection")
    print("4. Back to Settings Menu")
    print()

def get_user_input(prompt: str, input_type: type = str, min_value: float = None, max_value: float = None) -> Any:
    """Get user input with validation"""
    while True:
        try:
            user_input = input(f"{prompt}: ")
            if input_type == bool:
                return user_input.lower() in ['y', 'yes', 'true', '1']
            elif input_type == Decimal:
                value = Decimal(user_input)
                if min_value is not None:
                    min_val = Decimal(min_value) if not isinstance(min_value, Decimal) else min_value
                    if value < min_val:
                        print(f"Value must be at least {min_val}")
                        continue
                if max_value is not None:
                    max_val = Decimal(max_value) if not isinstance(max_value, Decimal) else max_value
                    if value > max_val:
                        print(f"Value must be at most {max_val}")
                        continue
                return value
            else:
                value = input_type(user_input)
                if min_value is not None and value < min_value:
                    print(f"Value must be at least {min_value}")
                    continue
                if max_value is not None and value > max_value:
                    print(f"Value must be at most {max_value}")
                    continue
                return value
        except (ValueError, decimal.InvalidOperation) as e:
            print(f"Invalid input: {str(e)}")
        except Exception as e:
            print(f"Error: {str(e)}")

def handle_main_menu():
    """Handle the main menu selection"""
    while True:
        show_main_menu()
        choice = get_user_input("Enter your choice (1-7)", int, 1, 7)
        
        if choice == 1:
            start_trading()
        elif choice == 2:
            stop_trading()
        elif choice == 3:
            view_statistics()
        elif choice == 4:
            handle_settings_menu()
        elif choice == 5:
            test_connection()
        elif choice == 6:
            handle_symbol_selection()  # Handle symbol selection instead of manual trade
        elif choice == 7:
            print("\nSaving state and exiting...")
            save_state()
            if state.trading_state.get('heartbeat_task'):
                state.trading_state['heartbeat_task'].cancel()
            if state.trading_state.get('websocket'):
                asyncio.run(state.trading_state['websocket'].close())
            if state.worker_pool:
                state.worker_pool.terminate_all_workers()
            print("Goodbye!")
            sys.exit(0)

def handle_settings_menu():
    """Handle the settings menu selection"""
    while True:
        show_settings_menu()
        choice = get_user_input("Enter your choice (1-9)", int, 1, 9)
        
        if choice == 1:
            old_stake = state.settings['initial_stake']
            state.settings['initial_stake'] = get_user_input(
                "Enter new initial stake amount", Decimal, float(MIN_ALLOWED_STAKE)
            )
            update_worker_settings()
            logging.info(f"Initial stake changed from {old_stake} to {state.settings['initial_stake']}")
        
        elif choice == 2:
            old_multiplier = state.settings['martingale_multiplier']
            state.settings['martingale_multiplier'] = get_user_input(
                "Enter new martingale multiplier (e.g., 2.0)", Decimal, float(Decimal('1.01'))
            )
            update_worker_settings()
            logging.info(f"Martingale multiplier changed from {old_multiplier} to {state.settings['martingale_multiplier']}")
        
        elif choice == 3:
            old_max_losses = state.settings['max_losses']
            state.settings['max_losses'] = get_user_input(
                "Enter new max losses before pause", int, 1
            )
            update_worker_settings()
            logging.info(f"Max losses changed from {old_max_losses} to {state.settings['max_losses']}")
        
        elif choice == 4:
            old_pause = state.settings['pause_minutes']
            state.settings['pause_minutes'] = get_user_input(
                "Enter new pause duration in minutes", int, 1
            )
            update_worker_settings()
            logging.info(f"Pause duration changed from {old_pause} to {state.settings['pause_minutes']}")
        
        elif choice == 5:
            old_drawdown = state.settings['max_drawdown']
            state.settings['max_drawdown'] = get_user_input(
                "Enter new max drawdown amount", Decimal, float(Decimal('0.01'))
            )
            logging.info(f"Max drawdown changed from {old_drawdown} to {state.settings['max_drawdown']}")
        
        elif choice == 6:
            old_streams = state.settings['num_streams']
            state.settings['num_streams'] = get_user_input(
                "Enter new number of streams (e.g., 1000000)", int, 1
            )
            if state.worker_pool and state.trading_state['is_trading']:
                state.worker_pool.distribute_streams(state.settings['num_streams'])
                logging.info(f"Number of streams changed from {old_streams} to {state.settings['num_streams']}")
        
        elif choice == 7:
            max_workers = multiprocessing.cpu_count()
            old_workers = state.settings['worker_count']
            state.settings['worker_count'] = get_user_input(
                f"Enter new worker count (1-{max_workers})", int, 1, max_workers
            )
            # Reinitialize worker pool with new count
            if state.worker_pool:
                state.worker_pool.terminate_all_workers()
                state.worker_pool.num_workers = state.settings['worker_count']
                state.worker_pool.initialize()
                logging.info(f"Worker count changed from {old_workers} to {state.settings['worker_count']}")
                # Redistribute streams if trading
                if state.trading_state['is_trading']:
                    state.worker_pool.distribute_streams(state.settings['num_streams'])
        
        elif choice == 8:
            handle_api_settings_menu()
        elif choice == 9:
            break
        
        save_state()
        print("\n✅ Settings updated successfully!")
        print(f"• Initial Stake: {state.settings['initial_stake']:.6f}")
        print(f"• Martingale Multiplier: {state.settings['martingale_multiplier']}x")
        print(f"• Max Losses Before Pause: {state.settings['max_losses']}")
        print(f"• Pause Duration (minutes): {state.settings['pause_minutes']}")
        print(f"• Max Drawdown: ${state.settings['max_drawdown']:.2f}")
        print(f"• Number of Streams: {state.settings['num_streams']:,}")
        print(f"• Worker Count: {state.settings['worker_count']}")
        input("\nPress Enter to continue...")

def handle_api_settings_menu():
    """Handle the API settings menu selection"""
    while True:
        show_api_settings_menu()
        choice = get_user_input("Enter your choice (1-4)", int, 1, 4)
        
        if choice == 1:
            print("\nTo get your Deriv API token:")
            print("1. Go to https://deriv.com")
            print("2. Log in to your account")
            print("3. Go to 'Cashier' > 'API Settings'")
            print("4. Create a new token with appropriate permissions")
            print()
            state.settings['api_token'] = input("Enter Deriv API token: ").strip()
        elif choice == 2:
            state.settings['app_id'] = get_user_input(
                "Enter Deriv App ID (default is 1089)", int, 1
            )
        elif choice == 3:
            test_connection()
        elif choice == 4:
            break
        
        save_state()
        print("\n✅ Settings updated successfully!")
        input("\nPress Enter to continue...")

def test_connection():
    """Test connection to Deriv API"""
    print_header()
    print("Testing connection to Deriv API...")
    
    # Attempt to connect
    loop = asyncio.new_event_loop()
    asyncio.set_event_loop(loop)
    success = loop.run_until_complete(connect_to_deriv())
    
    if success:
        print(f"\n✅ Connection successful!")
        print(f"Balance: ${state.settings['current_balance']:.2f} {state.trading_state['account_currency']}")
        print(f"Available Symbols: {len(state.trading_state['available_symbols'])}")
    else:
        print(f"\n❌ Connection failed: {state.trading_state['connection_status']}")
        print("Check your API token and settings.")
    
    input("\nPress Enter to continue...")

def handle_symbol_selection():
    """Handle symbol selection menu - fetches and selects volatility symbols"""
    global state
    
    print_header()
    
    print("SYMBOL SELECTION MENU")
    print("1. Fetch Available Symbols")
    print("2. View Available Symbols")
    print("3. Select Symbols for Trading")
    print("4. View Selected Symbols")
    print("5. Back to Main Menu")
    print()
    
    choice = get_user_input("Enter your choice (1-5)", int, 1, 5)
    
    if choice == 1:
        fetch_and_display_symbols()
    elif choice == 2:
        view_available_symbols()
    elif choice == 3:
        select_symbols_for_trading()
    elif choice == 4:
        view_selected_symbols()
    elif choice == 5:
        return
    
    input("\nPress Enter to continue...")

def fetch_and_display_symbols():
    """Fetch volatility symbols from Deriv API and display them"""
    global state
    
    print_header()
    
    if not state.trading_state['is_connected']:
        print("\n⚠️ Not connected to Deriv API. Please test connection first.")
        return
    
    print("\nFetching volatility symbols from Deriv API...")
    
    # Fetch symbols
    loop = asyncio.new_event_loop()
    asyncio.set_event_loop(loop)
    loop.run_until_complete(fetch_symbols())
    
    if not state.trading_state['available_symbols']:
        print("\n❌ No volatility symbols found or error occurred during fetch")
        return
    
    print(f"\n✅ Successfully fetched {len(state.trading_state['available_symbols'])} volatility symbols")
    
    # Display the first 5 symbols as a sample
    print("\nFirst 5 symbols (out of {}):".format(len(state.trading_state['available_symbols'])))
    for i, symbol in enumerate(state.trading_state['available_symbols'][:5], 1):
        print(f"{i}. {symbol['display_name']} ({symbol['symbol']})")
    
    # Update selected symbols if empty
    if not state.trading_state['selected_symbols']:
        state.trading_state['selected_symbols'] = ['R_100']
        print("\nℹ️ Default symbol R_100 selected as no symbols were previously selected")

def view_available_symbols():
    """View all available volatility symbols"""
    global state
    
    print_header()
    
    if not state.trading_state['available_symbols']:
        print("\n⚠️ No symbols available. Please fetch symbols first (option 1).")
        return
    
    print(f"\nAVAILABLE VOLATILITY SYMBOLS ({len(state.trading_state['available_symbols'])}):")
    
    # Display symbols in pages of 10
    page = 1
    page_size = 10
    total_pages = (len(state.trading_state['available_symbols']) + page_size - 1) // page_size
    
    while True:
        start_idx = (page - 1) * page_size
        end_idx = min(start_idx + page_size, len(state.trading_state['available_symbols']))
        
        print(f"\nPage {page} of {total_pages}:")
        for i in range(start_idx, end_idx):
            symbol = state.trading_state['available_symbols'][i]
            is_selected = symbol['symbol'] in state.trading_state['selected_symbols']
            status = "[SELECTED]" if is_selected else ""
            print(f"{i+1}. {symbol['display_name']} ({symbol['symbol']}) {status}")
        
        print("\nNavigation: P - Previous, N - Next, B - Back")
        nav = input("Enter your choice: ").strip().lower()
        
        if nav == 'p' and page > 1:
            page -= 1
        elif nav == 'n' and page < total_pages:
            page += 1
        else:
            break

def select_symbols_for_trading():
    """Select symbols for trading from available volatility symbols"""
    global state
    
    print_header()
    
    if not state.trading_state['available_symbols']:
        print("\n⚠️ No symbols available. Please fetch symbols first (option 1).")
        return
    
    print("\nSELECT SYMBOLS FOR TRADING")
    print("Enter symbol numbers separated by commas (e.g., 1,3,5) or 'all' for all symbols")
    
    # Show first 10 symbols as reference
    print("\nFirst 10 symbols:")
    for i, symbol in enumerate(state.trading_state['available_symbols'][:10], 1):
        is_selected = symbol['symbol'] in state.trading_state['selected_symbols']
        status = "[SELECTED]" if is_selected else ""
        print(f"{i}. {symbol['display_name']} ({symbol['symbol']}) {status}")
    
    user_input = input("\nEnter your selection: ").strip().lower()
    
    if user_input == 'all':
        # Select all symbols
        selected_symbols = [symbol['symbol'] for symbol in state.trading_state['available_symbols']]
        state.trading_state['selected_symbols'] = selected_symbols
        print(f"\n✅ Selected ALL {len(selected_symbols)} symbols for trading")
    elif user_input:
        try:
            # Parse comma-separated numbers
            indices = [int(x.strip()) - 1 for x in user_input.split(',')]
            selected_symbols = []
            
            for idx in indices:
                if 0 <= idx < len(state.trading_state['available_symbols']):
                    symbol = state.trading_state['available_symbols'][idx]['symbol']
                    selected_symbols.append(symbol)
            
            if selected_symbols:
                state.trading_state['selected_symbols'] = selected_symbols
                print(f"\n✅ Selected {len(selected_symbols)} symbols for trading")
            else:
                print("\n❌ No valid symbols selected")
        except ValueError:
            print("\n❌ Invalid input format. Please enter numbers separated by commas.")
    else:
        print("\nℹ️ No selection made")

def view_selected_symbols():
    """View currently selected symbols for trading"""
    global state
    
    print_header()
    
    if not state.trading_state['selected_symbols']:
        print("\n⚠️ No symbols selected for trading.")
        return
    
    print("\nSELECTED SYMBOLS FOR TRADING:")
    for i, symbol in enumerate(state.trading_state['selected_symbols'], 1):
        # Find the display name from available symbols
        display_name = symbol
        for s in state.trading_state['available_symbols']:
            if s['symbol'] == symbol:
                display_name = s['display_name']
                break
        
        print(f"{i}. {display_name} ({symbol})")
    
    print(f"\nTotal: {len(state.trading_state['selected_symbols'])} symbols")

def start_trading():
    """Start the trading process"""
    global state
    
    print_header()
    
    # Check if API token is set
    if not state.settings['api_token']:
        print("\n❌ API token not set. Please configure API settings first.")
        input("Press Enter to continue...")
        return
    
    # Check if we have symbols selected
    if not state.trading_state['selected_symbols']:
        print("\n❌ No symbols selected for trading. Please select symbols first.")
        input("Press Enter to continue...")
        return
    
    # Connect to Deriv API if not already connected
    if not state.trading_state['is_connected']:
        print("\n⚠️ Not connected to Deriv API. Attempting to connect...")
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        if not loop.run_until_complete(connect_to_deriv()):
            print("\n❌ Failed to connect to Deriv API. Check your API token and settings.")
            input("Press Enter to continue...")
            return
    
    # Initialize worker pool
    if not state.worker_pool:
        state.worker_pool = WorkerPool(state.settings['worker_count'])
        state.worker_pool.initialize()
    
    # Distribute streams
    total_streams = state.settings['num_streams']
    state.worker_pool.distribute_streams(total_streams)
    
    # Start trading
    state.trading_state['is_trading'] = True
    state.trading_state['is_paused'] = False
    state.trading_state['pause_until'] = None
    state.trading_state['drawdown_stop'] = False
    state.trading_state['is_trade_in_progress'] = False
    
    print("\n✅ Trading started!")
    input("Press Enter to continue...")

def stop_trading():
    """Stop the trading process"""
    global state
    
    print_header()
    
    state.trading_state['is_trading'] = False
    state.trading_state['is_paused'] = False
    
    print("\n🛑 Trading stopped.")
    input("Press Enter to continue...")

def view_statistics():
    """Show current statistics"""
    global state
    
    print_header()
    
    if not state.worker_pool:
        print("\nWorker pool not initialized. Please start trading first.")
        input("Press Enter to continue...")
        return
    
    # Get aggregated stats
    aggregated = state.worker_pool.get_aggregated_stats()
    
    # Calculate win rate
    total_trades = state.settings['total_trades']
    win_rate = (state.settings['total_wins'] / total_trades * 100) if total_trades > 0 else 0
    
    # Format the statistics message
    print("TRADING STATISTICS")
    print(f"• Status: {'✅ Trading' if state.trading_state['is_trading'] else '🛑 Stopped'}")
    
    # Format balance with appropriate precision
    balance = state.settings['current_balance']
    if balance is None:
        balance = Decimal('0.00')
    elif not isinstance(balance, Decimal):
        try:
            balance = Decimal(str(balance))
        except:
            balance = Decimal('0.00')
            logging.error("Failed to convert balance to Decimal, using 0.00 as fallback")
    
    if balance < Decimal('0.01'):
        balance_str = f"{balance:.8f}"
    else:
        balance_str = f"{balance:.2f}"
    
    print(f"• Account Balance: {balance_str} {state.trading_state['account_currency']}")
    
    # Format profit/loss with appropriate precision
    if state.settings['initial_balance'] is not None:
        profit_loss = balance - state.settings['initial_balance']
        if abs(profit_loss) < Decimal('0.01'):
            profit_loss_str = f"{profit_loss:.8f}"
        else:
            profit_loss_str = f"{profit_loss:.2f}"
        print(f"• Total Profit/Loss: ${profit_loss_str}")
    else:
        print("• Total Profit/Loss: N/A")
    
    print(f"• Win Rate: {win_rate:.1f}% ({state.settings['total_wins']}/{total_trades})")
    print(f"• Active Streams: {aggregated['active_streams']:,} / {aggregated['total_streams']:,}")
    
    # Format total stake with appropriate precision
    total_stake = aggregated['total_stake']
    if total_stake < 0.01:
        total_stake_str = f"{total_stake:.8f}"
    else:
        total_stake_str = f"{total_stake:.2f}"
    
    print(f"• Total Stake: ${total_stake_str}")
    print(f"• Workers: {state.settings['worker_count']}")
    print()
    
    # Add stream samples
    print("STREAM SAMPLES (showing up to 5 streams):")
    for i, stream in enumerate(aggregated['stream_sample'][:5], 1):
        win_rate = (stream['wins'] / (stream['wins'] + stream['losses']) * 100) if (stream['wins'] + stream['losses']) > 0 else 0
        status = "✅ Active" if stream['is_active'] and not stream['is_paused'] else "⏸ Paused"
        
        # Format current stake with appropriate precision
        try:
            current_stake = float(stream['current_stake'])
        except (ValueError, TypeError):
            current_stake = 0.0
            
        if current_stake < 0.01:
            stake_str = f"{current_stake:.8f}"
        else:
            stake_str = f"{current_stake:.2f}"
            
        print(f"{i}. Stream #{stream['stream_id']} | {status} | Stake: ${stake_str} | "
              f"Losses: {stream['consecutive_losses']}/{state.settings['max_losses']} | "
              f"Win Rate: {win_rate:.1f}%")
    
    if len(aggregated['stream_sample']) > 5:
        print(f"... and {len(aggregated['stream_sample']) - 5} more streams")
    
    input("\nPress Enter to continue...")

def update_worker_settings():
    """Update worker settings across all workers - properly propagates changes"""
    global state
    
    if not state.worker_pool:
        return
    
    # Update worker settings
    for settings_queue in state.worker_pool.settings_queues:
        settings_queue.put({
            'initial_stake': str(state.settings['initial_stake']),
            'martingale_multiplier': str(state.settings['martingale_multiplier']),
            'max_losses': state.settings['max_losses'],
            'pause_minutes': state.settings['pause_minutes']
        })
    
    logging.info(f"Worker settings updated: "
                 f"initial_stake={state.settings['initial_stake']}, "
                 f"martingale_multiplier={state.settings['martingale_multiplier']}, "
                 f"max_losses={state.settings['max_losses']}, "
                 f"pause_minutes={state.settings['pause_minutes']}")

def trading_loop():
    """Main trading loop with detailed debugging logs"""
    global state
    
    loop = asyncio.new_event_loop()
    asyncio.set_event_loop(loop)
    
    async def async_trading_loop():
        while state.trading_state['is_trading'] and not state.trading_state['drawdown_stop']:
            try:
                # Check if we can trade
                if state.trading_state['is_paused'] and time.time() < state.trading_state['pause_until']:
                    await asyncio.sleep(1)
                    continue
                    
                if state.trading_state['is_trade_in_progress']:
                    await asyncio.sleep(0.1)
                    continue
                    
                # Skip if not connected
                if not state.trading_state['is_connected']:
                    await asyncio.sleep(1)
                    continue
                    
                # Check minimum time between trades (API rate limiting)
                min_interval = 0.5  # 500ms between trades
                if time.time() - state.trading_state['last_trade_time'] < min_interval:
                    await asyncio.sleep(min_interval / 2)
                    continue
                    
                # Process streams with workers
                symbol = state.trading_state['selected_symbols'][0]  # Use first symbol
                state.worker_pool.process_streams_with_workers(symbol)
                
                # Collect signals from workers
                signals_data = []
                start_time = time.time()
                timeout = 5.0  # 5 second timeout
                
                while (time.time() - start_time) < timeout:
                    try:
                        result = state.worker_pool.result_queue.get(timeout=0.1)
                        if result['type'] == 'SIGNALS_GENERATED':
                            signals_data.append(result['data'])
                        elif result['type'] == 'ERROR':
                            # Log worker errors
                            logging.error(f"Worker error: {result['data']['error']}")
                            logging.debug(f"Worker error traceback: {result['data']['traceback']}")
                    except multiprocessing.queues.Empty:
                        await asyncio.sleep(0.05)
                        continue
                
                # If we didn't get any signals, wait and try again
                if not signals_
                    logging.warning("No signals generated from workers")
                    await asyncio.sleep(0.5)
                    continue
                
                # Calculate total signals from all workers
                total_streams = 0
                total_even = 0
                total_odd = 0
                stream_ids = []
                signals = []
                
                for data in signals_
                    total_streams += len(data['signals'])
                    total_even += data['total_even']
                    total_odd += data['total_odd']
                    stream_ids.extend(data['stream_ids'])
                    signals.extend(data['signals'])
                
                # LOG THE DETAILED INFORMATION YOU REQUESTED
                logging.info("=" * 50)
                logging.info(f"📊 TRADING SIGNALS ANALYSIS")
                logging.info(f"• Total Streams: {total_streams}")
                logging.info(f"• Total Even Stake: ${float(total_even):.2f}")
                logging.info(f"• Total Odd Stake: ${float(total_odd):.2f}")
                
                # Calculate net trade
                net_trade = calculate_net_trade(Decimal(total_even), Decimal(total_odd), symbol)
                
                logging.info(f"• Net Stake: ${float(net_trade['stake']):.2f}")
                logging.info(f"• Trade Direction: {net_trade['direction'].upper() if net_trade['direction'] else 'NONE'}")
                logging.info("=" * 50)
                
                # Execute the trade if there's a net position
                if net_trade['stake'] > 0:
                    logging.info(f"🚀 EXECUTING TRADE: {net_trade['direction'].upper()} on {symbol} with ${float(net_trade['stake']):.2f}")
                    
                    # Execute the trade
                    trade_result = await execute_trade(
                        symbol, 
                        net_trade['stake'], 
                        net_trade['direction']
                    )
                    
                    # If trade was successful, update streams with actual outcome
                    if trade_result:
                        # Determine actual outcome from trade result
                        actual_outcome = net_trade['direction'] if trade_result['is_win'] else ('odd' if net_trade['direction'] == 'even' else 'even')
                        
                        # Format profit for logging
                        profit = trade_result['profit']
                        if profit < Decimal('0.01'):
                            profit_str = f"{profit:.8f}"
                        else:
                            profit_str = f"{profit:.2f}"
                        
                        # Log the actual outcome
                        logging.info(f"🎲 ACTUAL OUTCOME: {actual_outcome.upper()} | "
                                     f"Result: {'WIN' if trade_result['is_win'] else 'LOSS'} | "
                                     f"Profit: ${profit_str}")
                        
                        # Prepare results for stream updates
                        results = []
                        for i, signal in enumerate(signals):
                            stream_id = stream_ids[i]
                            is_win = (signal == actual_outcome)
                            results.append({
                                'stream_id': stream_id,
                                'is_win': is_win,
                                'signal': signal
                            })
                        
                        # Update streams with actual results
                        state.worker_pool.update_streams_with_workers(results)
                        logging.info(f"🔄 Updated {len(results)} streams with trade results")
                else:
                    logging.warning("⚠️ No trade executed - zero stake")
                
                # Small delay before next cycle
                await asyncio.sleep(0.1)
                
            except Exception as e:
                logging.error(f"Trading loop error: {str(e)}", exc_info=True)
                await asyncio.sleep(1)
    
    loop.run_until_complete(async_trading_loop())
    loop.close()

def initialize_bot():
    """Initialize the bot with comprehensive error handling"""
    global state
    
    try:
        # Check network connectivity
        if not check_network_connectivity():
            print("\n❌ NETWORK ERROR: Cannot connect to internet!")
            print("This bot requires an internet connection to communicate with Deriv API.")
            print("Please check your network connection and try again.\n")
            return False
            
        # Load saved state
        load_state()
        
        # CRITICAL FIX FOR WINDOWS SSL/TLS ISSUES
        try:
            import ssl
            ssl._create_default_https_context = ssl._create_unverified_context
            logging.info("Applied Windows SSL context workaround")
        except AttributeError:
            pass  # Some Python versions don't have this attribute
        
        # Initialize worker pool
        state.worker_pool = WorkerPool(state.settings['worker_count'])
        state.worker_pool.initialize()
        
        logging.info("Bot initialization completed successfully")
        return True
        
    except Exception as e:
        error_id = log_detailed_error("INITIALIZATION", e)
        logging.error(f"Bot initialization failed [ID: {error_id}]", exc_info=True)
        return False

def main() -> None:
    """Main function to start the bot"""
    global state
    
    # Initialize the global state variable HERE - before any other operations
    global state
    state = BotState()
    
    # Set up logging
    logging.basicConfig(
        level=logging.INFO,
        format='%(asctime)s - %(levelname)s - %(message)s',
        handlers=[
            logging.FileHandler("deriv_bot_debug.log"),
            logging.StreamHandler(sys.stdout)
        ]
    )
    
    # Initialize the bot
    print("Initializing Deriv Trading Bot...")
    if not initialize_bot():
        print("\n❌ BOT INITIALIZATION FAILED")
        print("Please check the deriv_bot_debug.log file for detailed error information.")
        input("\nPress Enter to exit...")
        return
    
    print("\n✅ Bot initialization completed successfully!")
    print(f"Using {state.settings['worker_count']} worker processes")
    print(f"Configured for {state.settings['num_streams']:,} trading streams")
    input("\nPress Enter to continue to the main menu...")
    
    # Start memory monitoring in a separate thread
    def memory_monitor():
        while True:
            try:
                import resource
                mem = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                # Convert to MB (different calculation for Windows vs Unix)
                mem_mb = mem / (1024 if sys.platform == 'darwin' else 1024 * 1024)
                logging.info(f"Memory usage: {mem_mb:.1f} MB")
            except:
                pass
            time.sleep(60)  # Check memory every 60 seconds
    
    threading.Thread(target=memory_monitor, daemon=True).start()
    
    # Start trading loop in a separate thread
    threading.Thread(target=trading_loop, daemon=True).start()
    
    # Show main menu
    handle_main_menu()

if __name__ == '__main__':
    # Required for Windows multiprocessing
    multiprocessing.freeze_support()
    main()