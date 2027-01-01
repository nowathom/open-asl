import type { Piece, PieceId, QueryEnv, RuleModule, SideId } from '@asl/engine';
import { hexOfLoc, type LocId } from '../common/location';
import { otherSide, personnelAt, statics, swHeldBy, unitsAt } from '../common/pieces';
import { ppCarried, type MoveState } from '../sk1/movement';
import { moveLoc } from '../sk1/moveState';
import { T, isBroken, mmc, pieceOf, ppOf, setTags, smc } from '../sk1/status';
import { inPlay } from '../sk1/terrain';

/** SL 6.1: the stacking limits of one side in a hex. */
const MAX_UNITS = 4;
const MAX_SQUADS = 3;
const MAX_WEAPON_PP = 10;
/** SL 5.73: what a squad may always carry one hex in the Advance Phase. */
const ADVANCE_PP = 5;
/** SL 5.74: a squad that carried this much in the Movement Phase fires no support weapon in the Advancing Fire Phase. */
const HEAVY_PP = 4;
/** SL 5.5, the Infantry Movement Costs Chart: along a road, half a MF. */
const ROAD_MF = 0.5;
/** On a unit whose load this Movement Phase bars its support weapons from the Advancing Fire Phase (SL 5.74). */
const HEAVY_LOAD = 'slHeavyLoad';

/** Why `side` may not end a phase with `joining` added to its units in `loc` (SL 6.1), or null. */
export function overstacked(env: QueryEnv, loc: LocId, side: SideId, joining: readonly PieceId[]): string | null {
  const units: Piece[] = [...personnelAt(env, loc, side).filter((p) => !joining.includes(p.id)), ...joining.map((u) => pieceOf(env, u))];
  if (units.filter((p) => mmc(env, p)).length > MAX_SQUADS) return `No more than ${MAX_SQUADS} squads may stack in a hex (SL 6.1)`;
  if (units.length > MAX_UNITS) return `No more than ${MAX_UNITS} units may stack in a hex (SL 6.1)`;
  const pp = units.flatMap((p) => swHeldBy(env.state, p.id)).reduce((n, w) => n + ppOf(env, w), 0);
  return pp > MAX_WEAPON_PP ? `No more than ${MAX_WEAPON_PP} portage points of support weapons may stack in a hex (SL 6.1)` : null;
}

/** What entering `to` from the neighbouring hex `from` costs `unit`. */
export const stepMf = (env: QueryEnv, unit: PieceId, from: LocId, to: LocId): number =>
  env.query('move.cost', { unit, from: hexOfLoc(from), to: hexOfLoc(to), viaRoad: statics(env).map.roadHexside?.(hexOfLoc(from), hexOfLoc(to)) ?? false }, 1);

/** The neighbouring hexes of `from` in play and free of enemy units (SL 5.6). */
export const openNeighbours = (env: QueryEnv, from: LocId, side: SideId): LocId[] =>
  statics(env)
    .map.neighbors(hexOfLoc(from))
    .filter((n) => statics(env).map.hex(n) && inPlay(env, n) && unitsAt(env, n, otherSide(env.state, side)).length === 0);

const mfLeft = (ms: MoveState) => Math.min(...ms.units.map((u) => (ms.allowance[u] ?? 0) - (ms.spent[u] ?? 0)));

/** Whether a stack in `at` with `mf` left can still step into a hex it may end its move in (SL 6.3). */
const mayMoveOn = (env: QueryEnv, units: readonly PieceId[], at: LocId, mf: number): boolean => {
  const side = pieceOf(env, units[0]!).side;
  return openNeighbours(env, at, side).some((n) => Math.max(...units.map((u) => stepMf(env, u, at, n))) <= mf && !overstacked(env, n, side, units));
};

/** Why a moving stack may not step into `to` for its stacking there (SL 6.1, 6.3), or null. */
export function stackStepIllegal(env: QueryEnv, units: readonly PieceId[], from: LocId, to: LocId, mf: number): string | null {
  const over = overstacked(env, to, pieceOf(env, units[0]!).side, units);
  if (!over) return null;
  return mayMoveOn(env, units, to, mf - Math.max(...units.map((u) => stepMf(env, u, from, to)))) ? null : `${over}, and the stack could not move on`;
}

/** A leader carries no more than three leader portage points (SL 5.71): one LMG, which costs him two (SL 5.7). */
const leaderLoadIllegal = (env: QueryEnv, unit: PieceId): string | null =>
  smc(env, pieceOf(env, unit)) && ppCarried(env, unit) > 1 ? `${unit}: a leader carries one LMG at most (SL 5.71); drop a weapon first` : null;

/** Squad Leader movement: one way to move, its own portage, road rate, stacking and advance. */
export const slMovementModule: RuleModule = {
  id: 'sl.movement',
  ref: 'SL 4.7, 5, 6',
  summary: 'Plain movement, ½ MF on roads, portage, stacking of four units, advance without exhaustion.',
  requires: ['sk1.movement', 'sk1.advance'],
  install(r) {
    r.contribute({
      id: 'sl.move.plainOnly',
      query: 'move.cannotStart',
      ref: 'SL 5',
      apply: (v, { doubleTime, assault, units }, env) =>
        v ?? (doubleTime ? 'Squad Leader has no Double Time' : assault ? 'Squad Leader has no Assault Movement' : (units.map((u) => leaderLoadIllegal(env, u)).find(Boolean) ?? null)),
    });
    r.contribute({
      id: 'sl.move.noSmoke',
      query: 'move.smokeIllegal',
      ref: 'SL 24.2',
      apply: (v) => v ?? 'Only Assault Engineers place Smoke in Squad Leader (SL 24.2)',
    });

    // The half-MF road rate takes the place of the Starter Kit's road bonus.
    r.contribute({ id: 'sl.move.noRoadBonus', query: 'move.roadRate', layer: 900, ref: 'SL 5.52', apply: () => false });
    r.contribute({ id: 'sl.move.road', query: 'move.cost', layer: 10, ref: 'SL 5.52', when: ({ viaRoad }) => viaRoad, apply: (v) => (v === 1 ? ROAD_MF : v) });
    // A LMG costs a leader two leader portage points, one of them free, and nobody shares his portage (SL 5.7, 5.72).
    r.contribute({ id: 'sl.ipc.leader', query: 'unit.ipc', layer: 900, ref: 'SL 5.7, 5.72', when: ({ unit }, env) => !!smc(env, pieceOf(env, unit)), apply: () => 0 });
    // Broken units abandon their support weapons before routing (SL 13.5).
    r.contribute({ id: 'sl.ipc.broken', query: 'unit.ipc', layer: 900, ref: 'SL 13.5', when: ({ unit }, env) => isBroken(pieceOf(env, unit)), apply: () => 0 });

    // Stacking may be exceeded during a move, never at its end (SL 6.3): judged by the two rules below, not hex by hex.
    r.contribute({ id: 'sl.stack.moving', query: 'stack.cap', layer: 900, ref: 'SL 6.3', when: (_c, env) => env.state.phase === 'MPh', apply: () => null });
    r.contribute({
      id: 'sl.stack.step',
      query: 'move.stepIllegal',
      ref: 'SL 6.1, 6.3',
      when: ({ ms }) => !!moveLoc(ms),
      apply: (v, { ms, to }, env) => v ?? stackStepIllegal(env, ms.units, moveLoc(ms)!, to, mfLeft(ms)),
    });
    r.contribute({
      id: 'sl.stack.end',
      query: 'move.endIllegal',
      ref: 'SL 6.3',
      apply(v, { ms }, env) {
        const at = moveLoc(ms);
        if (v || !at || !ms.units.length || ms.hexesEntered === 0) return v;
        const over = overstacked(env, at, pieceOf(env, ms.units[0]!).side, ms.units);
        return over && mayMoveOn(env, ms.units, at, mfLeft(ms)) ? `${over}: move on (SL 6.3)` : null;
      },
    });

    r.contribute({ id: 'sl.advance.noCx', query: 'advance.cx', layer: 900, ref: 'SL 4.7, 5.73', apply: () => false });
    r.contribute({
      id: 'sl.advance.limits',
      query: 'advance.illegal',
      ref: 'SL 5.73, 6.1',
      apply(v, { units, to, side }, env) {
        if (v) return v;
        const loaded = units.find((u) => mmc(env, pieceOf(env, u)) && ppCarried(env, u) > ADVANCE_PP);
        if (loaded) return `${loaded} may carry no more than ${ADVANCE_PP} portage points in an advance (SL 5.73)`;
        return units.map((u) => leaderLoadIllegal(env, u)).find(Boolean) ?? overstacked(env, to, side, units);
      },
    });

    r.on<{ id: PieceId }>({
      id: 'sl.move.heavyLoad',
      event: 'piece.moved',
      handler(ctx, ev) {
        const p = ctx.state.pieces[ev.payload.id];
        if (ctx.state.phase !== 'MPh' || !p || p.loc.kind !== 'hex' || p.tags[HEAVY_LOAD]) return;
        if (mmc(ctx, p) ? ppCarried(ctx, p.id) >= HEAVY_PP : smc(ctx, p) ? ppCarried(ctx, p.id) >= 1 : false) setTags(ctx, p.id, { [HEAVY_LOAD]: true });
      },
    });
    r.on<{ phase: string }>({
      id: 'sl.move.heavyLoad.end',
      event: 'turn.phaseEnded',
      handler(ctx, ev) {
        if (ev.payload.phase !== 'AFPh') return;
        for (const id of Object.keys(ctx.state.pieces).sort()) if (ctx.state.pieces[id]!.tags[HEAVY_LOAD]) setTags(ctx, id, { [HEAVY_LOAD]: null });
      },
    });
    r.contribute({
      id: 'sl.fire.heavyLoad',
      query: 'fire.illegal',
      ref: 'SL 5.74',
      when: ({ mode }) => mode === 'advancing',
      apply(v, { decl }, env) {
        if (v) return v;
        const held = decl.sw.find((w) => {
          const l = env.state.pieces[w]?.loc;
          return l?.kind === 'held' && env.state.pieces[l.by]?.tags[HEAVY_LOAD] === true;
        });
        return held ? `${held} was carried too heavily in the Movement Phase to fire now (SL 5.74)` : null;
      },
    });
  },
};

/** Whether `unit` has moved in the Movement Phase now being played. */
export const hasMoved = (p: Piece) => p.tags[T.moved] === true;
