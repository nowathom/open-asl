import type { Ctx, PieceId, QueryEnv, RuleModule } from '@asl/engine';
import { hexOfLoc, locOf, locationAt, type LocId } from '../common/location';
import { byId, defOf, hexOf, personnelAt, statics, swHeldBy } from '../common/pieces';
import { hasLos, knownEnemyUnits } from '../sk1/known';
import { ppCarried } from '../sk1/movement';
import { moveLoc } from '../sk1/moveState';
import { T, inMelee, isBroken, mmc, pieceOf, setTags, smc } from '../sk1/status';
import { inPlay } from '../sk1/terrain';
import { hasMoved, openNeighbours, overstacked, stackStepIllegal, stepMf } from './movement';

/** A tag of its own: full ASL's `berserk` is not Good Order, where SL's fires, advances and holds ground as any unit. */
export const SL_BERSERK = 'slBerserk';
const SQUAD_MF = 6;
const LEADER_MF = 8;
/** SL 14.6, 18.5: Desperation Morale is four less. */
const DESPERATION = 4;
/** What a berserk squad carries without slowing (SL 18.43); a leader's one point carries no machine gun. */
const SQUAD_PP = 3;

export const isSlBerserk = (env: QueryEnv, unit: PieceId): boolean => env.state.pieces[unit]?.tags[SL_BERSERK] === true;
/** Whether an original 2 on a Morale Check from enemy fire makes `unit` berserk: Russian infantry only (SL 18.4). */
export const mayGoBerserk = (env: QueryEnv, unit: PieceId): boolean => defOf(env, pieceOf(env, unit)).nationality === 'ru' && !isSlBerserk(env, unit);

function makeBerserk(ctx: Ctx, unit: PieceId) {
  setTags(ctx, unit, { [SL_BERSERK]: true, [T.broken]: null, [T.dm]: null });
  const at = locOf(ctx.state, pieceOf(ctx, unit));
  const spare = mmc(ctx, pieceOf(ctx, unit)) ? SQUAD_PP : 0;
  if (at && ppCarried(ctx, unit) > spare) for (const w of swHeldBy(ctx.state, unit).sort(byId)) ctx.emit('piece.moved', { id: w.id, loc: locationAt(at) });
}

/** `unit` goes berserk, and a leader may carry the unbroken units of his hex with him (SL 18.4, 18.5). */
export function goBerserk(ctx: Ctx, unit: PieceId) {
  makeBerserk(ctx, unit);
  ctx.emit('sl.berserk', { unit, joined: true });
  const p = pieceOf(ctx, unit);
  const leader = smc(ctx, p);
  const at = locOf(ctx.state, p);
  if (!leader || !at) return;
  for (const { id } of personnelAt(ctx, at, p.side).filter((x) => x.id !== unit && !isBroken(x) && mayGoBerserk(ctx, x.id)).sort(byId)) {
    const target = ctx.query('unit.morale', { unit: id, check: 'berserk' }, 0) - DESPERATION;
    const dr = ctx.roll(`${id} joining berserk ${unit}`).total;
    const joined = dr + leader.leadership <= target;
    if (joined) makeBerserk(ctx, id);
    ctx.emit('sl.berserk', { unit: id, joined, by: unit, dr, final: dr + leader.leadership, target });
  }
}

const chargeMemo = new WeakMap<object, Map<string, LocId[] | null>>();
/**
 * The next hexes of a berserk charge: the first steps of the shortest ways in MF to the nearest enemy unit in LOS
 * (SL 18.42), the enemy's own hex among them when adjacent; null when no enemy is in its LOS.
 */
export function chargeSteps(env: QueryEnv, unit: PieceId): LocId[] | null {
  let m = chargeMemo.get(env.state);
  if (!m) chargeMemo.set(env.state, (m = new Map()));
  const known = m.get(unit);
  if (known !== undefined) return known;
  const map = statics(env).map;
  const p = pieceOf(env, unit);
  const at = locOf(env.state, p);
  const inLos = at ? [...new Set(knownEnemyUnits(env, p.side).map((e) => hexOf(env.state, e)!))].filter((h) => hasLos(env, at, h)) : [];
  const near = Math.min(...inLos.map((h) => map.distance(hexOfLoc(at!), h)));
  const goals = new Set<LocId>(inLos.filter((h) => map.distance(hexOfLoc(at!), h) === near));
  const steps = new Set<LocId>();
  if (at && goals.size) {
    const cost = new Map<LocId, number>([[at, 0]]);
    const first = new Map<LocId, Set<LocId>>([[at, new Set()]]);
    const queue: LocId[] = [at];
    let best = Infinity;
    while (queue.length) {
      queue.sort((a, b) => cost.get(a)! - cost.get(b)! || (a < b ? -1 : 1));
      const h = queue.shift()!;
      if (cost.get(h)! > best) break;
      if (goals.has(h)) {
        best = cost.get(h)!;
        for (const s of first.get(h)!) steps.add(s);
        continue;
      }
      const next = [...openNeighbours(env, h, p.side), ...map.neighbors(hexOfLoc(h)).filter((n) => goals.has(n) && inPlay(env, n))];
      for (const n of next.sort()) {
        const nc = cost.get(h)! + stepMf(env, unit, h, n);
        if (!Number.isFinite(nc)) continue;
        const via = h === at ? [n] : [...first.get(h)!];
        const old = cost.get(n);
        if (old === undefined || nc < old) {
          cost.set(n, nc);
          first.set(n, new Set(via));
          queue.push(n);
        } else if (nc === old) for (const s of via) first.get(n)!.add(s);
      }
    }
  }
  const out = at && goals.size ? [...steps].sort() : null;
  m.set(unit, out);
  return out;
}

/** The step of its charge a stack could take now within `mf`, or undefined; never into an enemy hex (SL 5.6). */
function nextCharge(env: QueryEnv, units: readonly PieceId[], mf: number): LocId | undefined {
  const p = pieceOf(env, units[0]!);
  const at = locOf(env.state, p);
  if (!at) return undefined;
  const open = new Set(openNeighbours(env, at, p.side));
  return (chargeSteps(env, p.id) ?? []).find((n) => open.has(n) && units.every((u) => stepMf(env, u, at, n) <= mf) && !stackStepIllegal(env, units, at, n, mf));
}

const MUST_CHARGE = 'A berserk unit charges the nearest enemy unit in its LOS by the shortest way (SL 18.42)';

/** Berserk Russian infantry. */
export const slBerserkModule: RuleModule = {
  id: 'sl.berserk',
  ref: 'SL 18.4, 18.5',
  summary: 'An original 2 on a Morale Check from enemy fire sends Russian infantry on a berserk charge.',
  requires: ['sl.morale', 'sl.movement'],
  install(r) {
    r.event<{ unit: PieceId; joined: boolean; by?: PieceId; dr?: number; final?: number; target?: number }>({ type: 'sl.berserk', apply() {} });

    r.contribute({
      id: 'sl.berserk.mf',
      query: 'unit.mf',
      layer: 900,
      ref: 'SL 18.43',
      when: ({ unit }, env) => isSlBerserk(env, unit),
      apply: (_v, { unit, stack }, env) => (smc(env, pieceOf(env, unit)) || stack.some((u) => isSlBerserk(env, u) && smc(env, pieceOf(env, u))) ? LEADER_MF : SQUAD_MF),
    });
    r.contribute({
      id: 'sl.berserk.start',
      query: 'move.cannotStart',
      ref: 'SL 18.42',
      apply(v, { units }, env) {
        if (v || !units.some((u) => isSlBerserk(env, u))) return v;
        if (!units.every((u) => isSlBerserk(env, u))) return 'Berserk units move only with each other (SL 18.43)';
        const heavy = units.find((u) => ppCarried(env, u) > (mmc(env, pieceOf(env, u)) ? SQUAD_PP : 0));
        return heavy ? `${heavy} is berserk and may not carry weapons that slow it (SL 18.43)` : null;
      },
    });
    r.contribute({
      id: 'sl.berserk.step',
      query: 'move.stepIllegal',
      ref: 'SL 18.42',
      when: ({ ms }, env) => ms.units.some((u) => isSlBerserk(env, u)),
      apply(v, { ms, to }, env) {
        const way = v ? null : chargeSteps(env, ms.units[0]!);
        return v ?? (way && !way.includes(to) ? MUST_CHARGE : null);
      },
    });
    r.contribute({
      id: 'sl.berserk.keepGoing',
      query: 'move.endIllegal',
      ref: 'SL 18.42',
      when: ({ ms }, env) => !!moveLoc(ms) && ms.units.some((u) => isSlBerserk(env, u)),
      apply: (v, { ms }, env) => v ?? (nextCharge(env, ms.units, Math.min(...ms.units.map((u) => (ms.allowance[u] ?? 0) - (ms.spent[u] ?? 0)))) ? MUST_CHARGE : null),
    });
    r.contribute({
      id: 'sl.berserk.advance',
      query: 'advance.illegal',
      ref: 'SL 18.42',
      when: ({ units }, env) => units.some((u) => isSlBerserk(env, u)),
      apply(v, { units, to }, env) {
        if (v) return v;
        for (const u of units.filter((x) => isSlBerserk(env, x))) {
          const way = chargeSteps(env, u);
          if (way && !way.includes(to)) return MUST_CHARGE;
        }
        return null;
      },
    });
    r.contribute({
      id: 'sl.berserk.mustCharge',
      query: 'phase.endBlocked',
      ref: 'SL 18.42',
      when: (_c, env) => env.state.phase === 'MPh' || env.state.phase === 'APh',
      apply(v, _c, env) {
        if (v) return v;
        const { attacker, phase } = env.state;
        const idle = Object.values(env.state.pieces)
          .filter((p) => p.side === attacker && p.tags[SL_BERSERK] === true && p.loc.kind === 'hex' && !inMelee(env, locOf(env.state, p)))
          .sort(byId)
          .find((p) => {
            if (phase === 'MPh') return !hasMoved(p) && !env.query('move.cannotStart', { units: [p.id], doubleTime: false, assault: false }, null) && !!nextCharge(env, [p.id], env.query('unit.mf', { unit: p.id, stack: [p.id], doubleTime: false }, 0));
            return !p.tags['advanced'] && (chargeSteps(env, p.id) ?? []).some((n) => !overstacked(env, n, attacker, [p.id]));
          });
        return idle ? `${idle.id} is berserk and must charge first (SL 18.42)` : null;
      },
    });
    r.contribute({
      id: 'sl.berserk.noPrepFire',
      query: 'fire.illegal',
      ref: 'SL 18.42',
      when: ({ mode }) => mode === 'prep',
      apply(v, { decl }, env) {
        if (v) return v;
        const firers = [...decl.units, ...decl.sw.flatMap((w) => { const l = env.state.pieces[w]?.loc; return l?.kind === 'held' ? [l.by] : []; })];
        const mad = firers.find((u) => isSlBerserk(env, u));
        return mad ? `${mad} is berserk and may not Prep Fire (SL 18.42)` : null;
      },
    });
  },
};
