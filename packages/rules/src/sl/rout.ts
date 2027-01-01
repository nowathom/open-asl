import type { Piece, PieceId, QueryEnv, RuleModule, SideId } from '@asl/engine';
import { hexOfLoc, locOf, type LocId } from '../common/location';
import { hexOf, statics } from '../common/pieces';
import { hasLos, knownEnemyUnits } from '../sk1/known';
import type { RoutCourse, RoutReason } from '../sk1/rout';
import { isBroken, mmc, pieceOf } from '../sk1/status';
import { terrainOf } from '../sk1/terrain';
import { openNeighbours, overstacked, stepMf } from './movement';

/** What one side's routs turn on in one position: its enemies, the LOS to them, and the open hexes they cover. */
interface Danger {
  enemies: Piece[];
  enemyHexes: LocId[];
  sees: (from: LocId, enemy: LocId) => boolean;
  covered: (hex: LocId) => boolean;
}
const dangerMemo = new WeakMap<object, Map<SideId, Danger>>();

function dangerTo(env: QueryEnv, side: SideId): Danger {
  let bySide = dangerMemo.get(env.state);
  if (!bySide) dangerMemo.set(env.state, (bySide = new Map()));
  const known = bySide.get(side);
  if (known) return known;
  const map = statics(env).map;
  const enemies = knownEnemyUnits(env, side);
  const los = new Map<string, boolean>();
  const sees = (from: LocId, enemy: LocId) => {
    const k = `${from}>${enemy}`;
    let v = los.get(k);
    if (v === undefined) los.set(k, (v = hasLos(env, from, enemy)));
    return v;
  };
  const open = new Map<LocId, boolean>();
  const covered = (hex: LocId) => {
    let v = open.get(hex);
    if (v === undefined) {
      v =
        env.query('hex.openGround', { hex: hexOfLoc(hex) }, false) &&
        enemies.some((e) => {
          const at = hexOf(env.state, e)!;
          return !isBroken(e) && (mmc(env, e)?.range ?? 0) >= map.distance(at, hexOfLoc(hex)) && sees(hex, at);
        });
      open.set(hex, v);
    }
    return v;
  };
  const danger: Danger = { enemies, enemyHexes: [...new Set(enemies.map((e) => hexOf(env.state, e)!))].sort(), sees, covered };
  bySide.set(side, danger);
  return danger;
}

const isCover = (env: QueryEnv, hex: LocId) => !!terrainOf(env, hex).routShelter;
const beside = (env: QueryEnv, hex: LocId, d: Danger) => d.enemyHexes.some((e) => statics(env).map.distance(hexOfLoc(hex), e) <= 1);

interface Ways {
  /** The fewest MF from the unit to the nearest cover it may stop in; null where no legal way leads to one. */
  ends: LocId[];
  steps: LocId[];
}
const waysMemo = new WeakMap<object, Map<string, Ways | null>>();

/**
 * The shortest legal ways in MF from `at` to cover (SL 13.43): never closer to an enemy unit seen on the way (SL 13.41),
 * nor into open ground an unbroken one covers (SL 13.42). Cover beside an enemy, or full, is passed through (SL 13.2, 13.44).
 */
function waysToCover(env: QueryEnv, unit: PieceId, at: LocId, start: LocId, seenBefore: ReadonlySet<LocId>): Ways | null {
  let byKey = waysMemo.get(env.state);
  if (!byKey) waysMemo.set(env.state, (byKey = new Map()));
  const key = `${unit}@${at}<${start}:${[...seenBefore].sort().join(',')}`;
  const memo = byKey.get(key);
  if (memo !== undefined) return memo;

  const map = statics(env).map;
  const side = pieceOf(env, unit).side;
  const d = dangerTo(env, side);
  const seen = new Set([...seenBefore, ...d.enemyHexes.filter((e) => d.sees(at, e))]);
  const legal = (from: LocId, to: LocId) =>
    !d.covered(to) && d.enemyHexes.every((e) => map.distance(hexOfLoc(to), e) >= map.distance(hexOfLoc(from), e) || !(seen.has(e) || d.sees(from, e)));
  const mayEnd = (hex: LocId) => hex !== start && isCover(env, hex) && !beside(env, hex, d) && !overstacked(env, hex, side, [unit]);

  const cost = new Map<LocId, number>([[at, 0]]);
  const prev = new Map<LocId, LocId[]>();
  const queue: LocId[] = [at];
  const ends: LocId[] = [];
  let nearest = Infinity;
  while (queue.length) {
    queue.sort((a, b) => cost.get(a)! - cost.get(b)! || (a < b ? -1 : 1));
    const h = queue.shift()!;
    const c = cost.get(h)!;
    if (c > nearest) break;
    if (h !== at && mayEnd(h)) {
      nearest = c;
      ends.push(h);
      continue;
    }
    for (const n of openNeighbours(env, h, side).sort()) {
      if (!legal(h, n)) continue;
      const nc = c + stepMf(env, unit, h, n);
      const old = cost.get(n);
      if (old === undefined || nc < old) {
        cost.set(n, nc);
        prev.set(n, [h]);
        queue.push(n);
      } else if (nc === old) prev.get(n)!.push(h);
    }
  }
  const steps = new Set<LocId>();
  const walked = new Set<LocId>();
  const walk = (h: LocId) => {
    if (walked.has(h)) return;
    walked.add(h);
    for (const p of prev.get(h) ?? []) {
      if (p === at) steps.add(h);
      else walk(p);
    }
  };
  ends.forEach(walk);
  const ways = ends.length ? { ends: ends.sort(), steps: [...steps].sort() } : null;
  byKey.set(key, ways);
  return ways;
}

/** Why a broken unit must rout (SL 13.2, 13.4, 13.45), or null where it may stay. */
function requirement(env: QueryEnv, unit: PieceId): RoutReason | null {
  const p = pieceOf(env, unit);
  const at = locOf(env.state, p)!;
  const d = dangerTo(env, p.side);
  // SL 13.2: an enemy unit "even if broken" drives it out.
  const near = d.enemies.find((e) => statics(env).map.distance(hexOf(env.state, e)!, hexOfLoc(at)) === 1);
  if (near) return { kind: 'adjacent', enemy: near.id, hex: hexOf(env.state, near)! };
  if (isCover(env, at)) return null;
  // In wheat or shellholes it may wait for a way to cover (the note to SL 13.42).
  if (!env.query('hex.openGround', { hex: hexOfLoc(at) }, false) && !waysToCover(env, unit, at, at, new Set())) return null;
  return { kind: 'noCover', hex: hexOfLoc(at) };
}

/** Where the rout of `unit` may go from `at` with the MF it has left. */
function course(env: QueryEnv, c: { unit: PieceId; at: LocId; start: LocId; spent: number; mf: number; seen: ReadonlySet<LocId> }): RoutCourse {
  const { unit, at, start } = c;
  const side = pieceOf(env, unit).side;
  const why = 'The unit must take the shortest way in MF to the nearest woods or building, never closer to an enemy nor across open ground he covers (SL 13.4)';
  // SL 13.44: having reached cover it stops.
  if (at !== start && isCover(env, at) && !beside(env, at, dangerTo(env, side)) && !overstacked(env, at, side, [unit])) return { steps: [], mayStop: true, ends: [at], why: 'The unit has reached cover and stops (SL 13.44)' };
  const ways = waysToCover(env, unit, at, start, c.seen);
  const steps = (ways?.steps ?? []).filter((n) => c.spent + stepMf(env, unit, at, n) <= c.mf);
  // Out of MF, it goes on in the next Rout Phase (SL 13.45).
  const spent = at !== start && steps.length === 0;
  return { steps, mayStop: spent && !overstacked(env, at, side, [unit]), ends: ways?.ends ?? [], why };
}

/** Squad Leader rout: to the nearest cover by the shortest safe way, without Interdiction or Low Crawl. */
export const slRoutModule: RuleModule = {
  id: 'sl.rout',
  ref: 'SL 13.2, 13.4',
  summary: 'Broken units seek woods or buildings by the shortest safe way, or are eliminated.',
  requires: ['sk1.rout', 'sl.movement', 'sl.rally'],
  install(r) {
    r.contribute({ id: 'sl.rout.requirement', query: 'rout.requirement', layer: 0, ref: 'SL 13.2, 13.4', apply: (_v, { unit }, env) => requirement(env, unit) });
    r.contribute({ id: 'sl.rout.course', query: 'rout.course', layer: 0, ref: 'SL 13.4', apply: (_v, c, env) => course(env, c) });
    r.contribute({ id: 'sl.rout.noInterdiction', query: 'rout.canInterdict', layer: 900, ref: 'SL 13.42', apply: () => false });
    // A unit short of MF may end beside an enemy, and must leave in the next Rout Phase (SL 13.2, 13.45).
    r.contribute({ id: 'sl.rout.endBeside', query: 'rout.mayEndBeside', layer: 900, ref: 'SL 13.2', apply: () => true });
  },
};
