// Session-trend bot for the xStocks 24h race (NVDAX, QQQX, SPYX, TSLAX vs USDC).
//
// Shape of the trade: the pools trade around the clock but the shares behind them do not, so
// almost all of the honest movement happens inside the US regular session (14:30-21:00 UTC in
// December). This bot therefore works the session and ignores the rest: it holds the two
// strongest trending names as a core, buys sharp pullbacks inside intact uptrends as a dip
// sleeve, and fires small momentum probes so the trade count clears the guardrail bar even on
// a quiet day. Everything is flattened before the close; nothing rides overnight.
//
// Costs shape every threshold: a round trip pays ~30 bps of fees and slippage plus a few bps
// of impact at these sizes, so entries demand a trend already moving faster than that, stops
// sit well outside one bar's noise, and tickets stay moderate ($50-$300 of a $1,000 start).

import { runBars, type BarsState, type OrderInput } from './vendor/makefun-bars.ts';

const USDC = 1_000_000n; // quote units per USDC

// Session clock, minutes of the UTC day. Regular session 14:30-21:00 UTC (09:30-16:00 ET).
const SESSION_START = 14 * 60 + 30;
const ENTRIES_FROM = SESSION_START + 5; // skip the first five noisy minutes
const ENTRIES_UNTIL = 20 * 60 + 40; // last new entries 20:40 UTC
const FLATTEN_AT = 20 * 60 + 55; // everything sold by 20:55 UTC

// Core sleeve: hold the strongest names while their hourly trend is up. Exits are deliberately
// slow: intraday pullbacks of 30-60 bps are normal in these pools, and a twitchy exit pays the
// ~30 bps round trip again on re-entry. The trailing stop does most of the work.
const CORE_SLOTS = 3;
// Index ETFs carry the full ticket; single names gap harder on idiosyncratic news, so they
// carry two thirds of it. Equal risk, roughly, rather than equal dollars.
const CORE_SIZE_ETF = 300n * USDC;
const CORE_SIZE_SINGLE = 200n * USDC;
const ETF_SYMBOLS = new Set(['SPYX', 'QQQX']);
const coreSize = (symbol: string) => (ETF_SYMBOLS.has(symbol) ? CORE_SIZE_ETF : CORE_SIZE_SINGLE);
const CORE_MOM30_MIN_BPS = 20; // enter only on a real half-hour uptrend
const CORE_MOM60_EXIT_BPS = -40; // trend break: hourly momentum clearly negative
const CORE_MIN_HOLD_MINUTES = 15; // trend exits cannot fire before this (stops exempt)
const CORE_STOP_BPS = -250;
const CORE_TRAIL_BPS = 180; // give back at most this much from the peak gain
const CORE_TRAIL_ARM_BPS = 100; // trailing stop arms once the gain reaches this

// Dip sleeve: buy a sharp 10-minute pullback inside an intact hourly uptrend.
const DIP_SIZE = 100n * USDC;
const DIP_TREND60_MIN_BPS = 20;
const DIP_PULL15_MAX_BPS = -45;
const DIP_STABILIZE3_MIN_BPS = -10; // the last 3 minutes must stop falling before a dip buy
const DIP_MAX_PER_SYMBOL = 2; // never catch the same knife three times
const DIP_TP_BPS = 60;
const DIP_SL_BPS = -90;
const DIP_MAX_MINUTES = 45;

// Probe sleeve: small momentum bursts, checked every 20 minutes of the session. These keep
// the fill count honest on flat days and ride the first leg of a move on trending ones.
const PROBE_SIZE = 80n * USDC;
const PROBE_EVERY_MINUTES = 15;
const PROBE_MOM15_MIN_BPS = 30;
const PROBE_MOM15_MAX_BPS = 150; // a vertical 15-minute burst is exhaustion, not an entry
const PROBE_MAX_EXTENSION_BPS = 80; // do not chase a price already this far above its slow EMA
const PROBE_TP_BPS = 70;
const PROBE_SL_BPS = -70;
const PROBE_MOM15_EXIT_BPS = -20; // momentum died
const PROBE_MIN_HOLD_MINUTES = 10; // momentum exits cannot fire before this (stops exempt)
const PROBE_MAX_MINUTES = 45;
const CORE_REENTRY_COOLDOWN_BARS = 45; // after a core exit, leave that name alone this long

// Participation fallback: if fills are scarce late in the session, small tickets on the least
// weak name keep the 20-fill guardrail reachable without forcing size into a falling tape.
const FALLBACK_FROM_MINUTE = 17 * 60;
const FALLBACK_MIN_FILLS = 22;
const FALLBACK_EVERY_MINUTES = 10;
const FALLBACK_SIZE = 50n * USDC;
const FALLBACK_MOM15_MIN_BPS = -10;
const FALLBACK_TP_BPS = 50;
const FALLBACK_SL_BPS = -80;
const FALLBACK_MAX_MINUTES = 30;

const GROSS_CAP_BPS = 9_200; // core (<=80%) plus one small sleeve ticket at a time
const HALT_EQUITY = 940n * USDC; // down 6% from the start: flatten and stop for the window
const ENTRY_SLIPPAGE_BPS = 40;
const EXIT_SLIPPAGE_BPS = 80;
const FLATTEN_SLIPPAGE_BPS = 300;
const REJECT_COOLDOWN_BARS = 2;

type Sleeve = 'core' | 'dip' | 'probe' | 'fallback';
interface Held { sleeve: Sleeve; entryT: number; peakPnlBps: number }
interface Tick { t: number; c: number }

const history = new Map<string, Tick[]>();
const emaFast = new Map<string, number>();
const emaSlow = new Map<string, number>();
const held = new Map<string, Held>();
const rejectCooldown = new Map<string, number>();
const coreCooldown = new Map<string, number>();
const dipCount = new Map<string, number>();
let halted = false;
let fillCount = 0;

const minuteOfDay = (t: number) => Math.floor(t / 60_000) % 1_440;

/** Close of `symbol` at or before `t - minutes`, or null when history does not reach back. */
function closeAgo(symbol: string, t: number, minutes: number): number | null {
  const ticks = history.get(symbol);
  if (!ticks || ticks.length === 0) return null;
  const target = t - minutes * 60_000;
  for (let i = ticks.length - 1; i >= 0; i--) {
    if (ticks[i]!.t <= target) return ticks[i]!.c;
  }
  return null;
}

/** Trailing return over `minutes` in bps, or null without enough history. */
function retBps(symbol: string, t: number, minutes: number): number | null {
  const ticks = history.get(symbol);
  if (!ticks || ticks.length === 0) return null;
  const then = closeAgo(symbol, t, minutes);
  if (then === null || then <= 0) return null;
  return (ticks[ticks.length - 1]!.c / then - 1) * 10_000;
}

/** Open PnL of a held position in bps of its cost (fees included in cost), or null. */
function pnlBps(state: BarsState, symbol: string): number | null {
  const p = state.positions.get(symbol);
  if (!p || p.cost === 0n) return null;
  const value = state.value(symbol, p.qty);
  return (Number(value - p.cost) / Number(p.cost)) * 10_000;
}

function grossBps(state: BarsState): number {
  let gross = 0n;
  for (const [symbol, p] of state.positions) gross += state.value(symbol, p.qty);
  return state.equity === 0n ? 0 : (Number(gross) / Number(state.equity)) * 10_000;
}

/** Fold this batch's bars into history and the EMAs; note rejected buys for the cooldown. */
function observe(state: BarsState, batch: { t: number; fills: readonly { symbol: string; side: string; status: string }[] }): void {
  for (const bar of state.hello.symbols) {
    const close = state.close(bar.symbol);
    if (close === null) continue;
    const ticks = history.get(bar.symbol) ?? [];
    const c = Number(close);
    if (ticks.length === 0 || ticks[ticks.length - 1]!.t < state.t) {
      ticks.push({ t: state.t, c });
      history.set(bar.symbol, ticks);
      const f = emaFast.get(bar.symbol);
      const s = emaSlow.get(bar.symbol);
      emaFast.set(bar.symbol, f === undefined ? c : f + (c - f) * (2 / 9));
      emaSlow.set(bar.symbol, s === undefined ? c : s + (c - s) * (2 / 22));
    }
  }
  for (const fill of batch.fills) {
    if (fill.status === 'filled') fillCount++;
    if (fill.side === 'buy' && fill.status === 'rejected') rejectCooldown.set(fill.symbol, state.seq + REJECT_COOLDOWN_BARS);
  }
  // Forget sleeve tags for positions the account no longer holds.
  for (const symbol of [...held.keys()]) if (!state.positions.has(symbol)) held.delete(symbol);
}

const trendUp = (symbol: string) => (emaFast.get(symbol) ?? 0) > (emaSlow.get(symbol) ?? 0);

/** Sell orders for every position whose exit rule fired this bar. */
function exits(state: BarsState): OrderInput[] {
  const orders: OrderInput[] = [];
  const m = minuteOfDay(state.t);
  for (const [symbol, p] of state.positions) {
    const meta = held.get(symbol);
    const pnl = pnlBps(state, symbol);
    if (meta && pnl !== null && pnl > meta.peakPnlBps) meta.peakPnlBps = pnl;
    let sell = false;
    if (halted || m >= FLATTEN_AT) sell = true;
    else if (meta && pnl !== null) {
      const heldMinutes = (state.t - meta.entryT) / 60_000;
      if (meta.sleeve === 'core') {
        const mom60 = retBps(symbol, state.t, 60);
        const trendBreak = heldMinutes >= CORE_MIN_HOLD_MINUTES && mom60 !== null && mom60 < CORE_MOM60_EXIT_BPS;
        sell =
          pnl <= CORE_STOP_BPS ||
          trendBreak ||
          (meta.peakPnlBps >= CORE_TRAIL_ARM_BPS && meta.peakPnlBps - pnl >= CORE_TRAIL_BPS);
      } else if (meta.sleeve === 'dip') {
        sell = pnl >= DIP_TP_BPS || pnl <= DIP_SL_BPS || heldMinutes >= DIP_MAX_MINUTES;
      } else if (meta.sleeve === 'fallback') {
        sell = pnl >= FALLBACK_TP_BPS || pnl <= FALLBACK_SL_BPS || heldMinutes >= FALLBACK_MAX_MINUTES;
      } else {
        const mom15 = retBps(symbol, state.t, 15);
        sell =
          pnl >= PROBE_TP_BPS ||
          pnl <= PROBE_SL_BPS ||
          heldMinutes >= PROBE_MAX_MINUTES ||
          (heldMinutes >= PROBE_MIN_HOLD_MINUTES && mom15 !== null && mom15 < PROBE_MOM15_EXIT_BPS);
      }
    }
    if (sell) {
      orders.push({ side: 'sell', symbol, qty: p.qty, max_slippage_bps: m >= FLATTEN_AT ? FLATTEN_SLIPPAGE_BPS : EXIT_SLIPPAGE_BPS });
      if (meta?.sleeve === 'core') coreCooldown.set(symbol, state.seq + CORE_REENTRY_COOLDOWN_BARS);
      held.delete(symbol);
    }
  }
  return orders;
}

/** A buy of `size` in `symbol` if cash, weight room and the gross cap all allow it. */
function tryBuy(state: BarsState, symbol: string, size: bigint, sleeve: Sleeve, committed: bigint): OrderInput | null {
  if (state.positions.has(symbol) || held.has(symbol)) return null;
  if ((rejectCooldown.get(symbol) ?? -1) >= state.seq) return null;
  if (state.close(symbol) === null) return null;
  const room = state.weightRoom(symbol);
  const cashLeft = state.cash - committed;
  const amount = size < room ? (size < cashLeft ? size : cashLeft) : room < cashLeft ? room : cashLeft;
  if (amount < BigInt(state.hello.fees.min_notional_quote_units)) return null;
  const grossAfter = grossBps(state) + (Number(amount) / Number(state.equity)) * 10_000;
  if (grossAfter > GROSS_CAP_BPS) return null;
  held.set(symbol, { sleeve, entryT: state.t, peakPnlBps: 0 });
  return { side: 'buy', symbol, notional_quote_units: amount, max_slippage_bps: ENTRY_SLIPPAGE_BPS };
}

/** Entry orders for this bar: core trend holds first, then dips, then the probe check. */
function entries(state: BarsState): OrderInput[] {
  const m = minuteOfDay(state.t);
  if (halted || m < ENTRIES_FROM || m >= ENTRIES_UNTIL) return [];
  const orders: OrderInput[] = [];
  let committed = 0n;
  const symbols = state.hello.symbols.map((s) => s.symbol);

  // Core: rank by 30-minute momentum, hold the strongest CORE_SLOTS names in an uptrend.
  const ranked = symbols
    .map((symbol) => ({ symbol, mom30: retBps(symbol, state.t, 30) }))
    .filter((x): x is { symbol: string; mom30: number } => x.mom30 !== null)
    .sort((a, b) => b.mom30 - a.mom30);
  const coreHeld = symbols.filter((s) => held.get(s)?.sleeve === 'core').length;
  for (const { symbol, mom30 } of ranked) {
    if (orders.filter((o) => o.side === 'buy').length + coreHeld >= CORE_SLOTS) break;
    const ticks = history.get(symbol);
    const lastClose = ticks && ticks.length > 0 ? ticks[ticks.length - 1]!.c : null;
    const slow = emaSlow.get(symbol);
    const aboveSlow = lastClose !== null && slow !== undefined && lastClose > slow;
    const mom60 = retBps(symbol, state.t, 60);
    if (mom30 < CORE_MOM30_MIN_BPS || !trendUp(symbol) || !aboveSlow) continue;
    if (mom60 !== null && mom60 <= 0) continue;
    if ((coreCooldown.get(symbol) ?? -1) >= state.seq) continue;
    const order = tryBuy(state, symbol, coreSize(symbol), 'core', committed);
    if (order) {
      orders.push(order);
      committed += coreSize(symbol);
    }
  }

  // Dips: a sharp 15-minute pullback while the hourly trend still points up, price still
  // above its slow EMA, and the last three minutes no longer falling. A pullback that has
  // already broken the slow EMA is a fade, not a dip.
  for (const symbol of symbols) {
    if ((dipCount.get(symbol) ?? 0) >= DIP_MAX_PER_SYMBOL) continue;
    const trend60 = retBps(symbol, state.t, 60);
    const pull15 = retBps(symbol, state.t, 15);
    const last3 = retBps(symbol, state.t, 3);
    if (trend60 === null || pull15 === null || last3 === null) continue;
    if (trend60 < DIP_TREND60_MIN_BPS || pull15 > DIP_PULL15_MAX_BPS || last3 < DIP_STABILIZE3_MIN_BPS) continue;
    const ticks = history.get(symbol);
    const lastClose = ticks && ticks.length > 0 ? ticks[ticks.length - 1]!.c : null;
    const slow = emaSlow.get(symbol);
    if (lastClose === null || slow === undefined || lastClose <= slow) continue;
    const order = tryBuy(state, symbol, DIP_SIZE, 'dip', committed);
    if (order) {
      orders.push(order);
      committed += DIP_SIZE;
      dipCount.set(symbol, (dipCount.get(symbol) ?? 0) + 1);
    }
  }

  // Probe: every PROBE_EVERY_MINUTES, back the strongest 15-minute momentum with a small
  // ticket, unless the price is already stretched far above its slow EMA (chasing a top).
  if (m % PROBE_EVERY_MINUTES === 0) {
    let best: { symbol: string; mom15: number } | null = null;
    for (const symbol of symbols) {
      if (state.positions.has(symbol)) continue;
      const mom15 = retBps(symbol, state.t, 15);
      if (mom15 !== null && (best === null || mom15 > best.mom15)) best = { symbol, mom15 };
    }
    if (best && best.mom15 >= PROBE_MOM15_MIN_BPS && best.mom15 <= PROBE_MOM15_MAX_BPS) {
      const ticks = history.get(best.symbol);
      const lastClose = ticks && ticks.length > 0 ? ticks[ticks.length - 1]!.c : null;
      const slow = emaSlow.get(best.symbol);
      const extended = lastClose !== null && slow !== undefined && lastClose > slow * (1 + PROBE_MAX_EXTENSION_BPS / 10_000);
      const aboveSlow = lastClose !== null && slow !== undefined && lastClose > slow;
      if (!extended && aboveSlow) {
        const order = tryBuy(state, best.symbol, PROBE_SIZE, 'probe', committed);
        if (order) orders.push(order);
      }
    }
  }

  // Participation fallback: late in the session with fills still scarce, take small tickets
  // on the least weak name so the 20-fill guardrail stays reachable on a flat or down day.
  if (m >= FALLBACK_FROM_MINUTE && fillCount < FALLBACK_MIN_FILLS && m % FALLBACK_EVERY_MINUTES === 0) {
    let best: { symbol: string; mom15: number } | null = null;
    for (const symbol of symbols) {
      if (state.positions.has(symbol)) continue;
      const mom15 = retBps(symbol, state.t, 15);
      if (mom15 !== null && (best === null || mom15 > best.mom15)) best = { symbol, mom15 };
    }
    if (best && best.mom15 >= FALLBACK_MOM15_MIN_BPS) {
      const order = tryBuy(state, best.symbol, FALLBACK_SIZE, 'fallback', committed);
      if (order) orders.push(order);
    }
  }
  return orders;
}

await runBars({
  onBatch(state, batch) {
    observe(state, batch);
    if (!halted && state.equity <= HALT_EQUITY) halted = true;
    const sells = exits(state);
    // Sells land at the next open and never fund this reply's buys; when cash is short the
    // buy side simply waits a bar, which entries() handles by sizing against cash on hand.
    return [...sells, ...entries(state)].slice(0, state.hello.caps.max_orders_per_bar);
  },
});
