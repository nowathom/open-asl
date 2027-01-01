import type { Action, Ctx, Location, PieceId, QueryEnv, RuleModule } from '@asl/engine';
import { hexOfLoc, locationAt, type LocId } from '../common/location';
import { PHASE_DECISION, askPhaseOwner } from '../common/turn';
import { FP, type FireAttackCtx, type ResolveFireFn } from '../sk1/fire';
import { phaseOwner } from '../sk1/firePhases';
import type { MoveState } from '../sk1/movement';
import { moveLoc } from '../sk1/moveState';
import { isBroken } from '../sk1/status';

/** The `ext` key of the Locations each unit spent MF in during the last Movement Phase (SL 16.1, 16.4). */
const TRACKS = 'sl.tracks';
/** The `ext` key of the movers now standing in a target hex they crossed, each with the position it goes back to (SL 16.3). */
const RETURNED = 'sl.returned';
/** SL 16.5: the dice roll modifier against a unit that moved in an Open Ground target hex. */
const MOVED_IN_OPEN_DRM = -2;

type Tracks = Record<PieceId, LocId[]>;
interface Returned {
  target: LocId;
  from: Record<PieceId, Location>;
}

/** The Locations `unit` spent MF in during the Movement Phase just played (SL 16.4). */
export const slTrack = (env: QueryEnv, unit: PieceId): readonly LocId[] => (env.state.ext[TRACKS] as Tracks | undefined)?.[unit] ?? [];
/** The movers put back in a hex they crossed for the next Defensive Fire attack, if any (SL 16.1). */
export const slReturned = (env: QueryEnv): Returned | undefined => env.state.ext[RETURNED] as Returned | undefined;

export type SlReturnAction = Action & { type: 'sl.return'; target: LocId; units: PieceId[] };

/** Why `unit` cannot be fired at in `target`, a hex it crossed, or null (SL 16.1, 16.3, 16.4). */
function returnIllegal(env: QueryEnv, unit: PieceId, target: LocId): string | null {
  const p = env.state.pieces[unit];
  if (!p || p.loc.kind !== 'hex' || p.side !== env.state.attacker) return `${unit} is not an enemy unit on the map`;
  if (isBroken(p)) return `${unit} is broken and stays where it broke (SL 16.3)`;
  if (!slTrack(env, unit).includes(target)) return `${unit} spent no MF in ${target} (SL 16.4)`;
  return null;
}

/** Send the movers not broken or eliminated back to where they ended their move (SL 16.3). */
function restore(ctx: Ctx) {
  const r = slReturned(ctx);
  if (!r) return;
  const back = Object.entries(r.from).filter(([id]) => {
    const p = ctx.state.pieces[id];
    return p?.loc.kind === 'hex' && !isBroken(p);
  });
  ctx.emit('sl.movers.restored', { units: Object.fromEntries(back) });
}

const movedInOpen = (env: QueryEnv, attack: FireAttackCtx, unit: PieceId) =>
  attack.mode === 'final' && slTrack(env, unit).includes(attack.target) && env.query('hex.openGround', { hex: hexOfLoc(attack.target) }, false);

/**
 * Squad Leader's Defensive Fire: none during the Movement Phase; in its own phase the defender may fire at a mover in any
 * hex it crossed. The defender first puts movers back in such a hex (`sl.return`), then attacks it as any other hex.
 */
export const slDefensiveFireModule: RuleModule = {
  id: 'sl.defensiveFire',
  ref: 'SL 4.4, 16',
  summary: 'Defensive Fire after movement, at movers in the hexes they crossed.',
  requires: ['sk1.movement', 'sk1.firePhases'],
  install(r) {
    r.contribute({ id: 'sl.noFirstFire', query: 'move.firstFireAvailable', layer: 900, ref: 'SL 4.4', apply: () => false });

    r.event<{ tracks: Tracks | null }>({
      type: 'sl.tracks',
      apply(d, p) {
        if (p.tracks) d.ext[TRACKS] = p.tracks;
        else delete d.ext[TRACKS];
      },
    });
    r.on<{ state: MoveState | null }>({
      id: 'sl.tracks.record',
      event: 'sk1.move.state',
      handler(ctx, ev) {
        const ms = ev.payload.state;
        const at = ms && moveLoc(ms);
        if (!ms || !at || ms.mfHere <= 0) return;
        const fresh = ms.units.filter((u) => !slTrack(ctx, u).includes(at));
        if (!fresh.length) return;
        const tracks = { ...(ctx.state.ext[TRACKS] as Tracks | undefined) };
        for (const u of fresh) tracks[u] = [...(tracks[u] ?? []), at];
        ctx.emit('sl.tracks', { tracks });
      },
    });

    // Not `piece.moved`: the unit does not move, so nothing that follows a move (control, DM for adjacency) may react.
    r.event<Returned>({
      type: 'sl.movers.returned',
      apply(d, p) {
        for (const id of Object.keys(p.from)) d.pieces[id]!.loc = locationAt(p.target);
        d.ext[RETURNED] = { target: p.target, from: p.from };
      },
    });
    r.event<{ units: Record<PieceId, Location> }>({
      type: 'sl.movers.restored',
      apply(d, p) {
        for (const [id, loc] of Object.entries(p.units)) d.pieces[id]!.loc = loc;
        delete d.ext[RETURNED];
      },
    });

    r.action<SlReturnAction>({
      type: 'sl.return',
      decisionKinds: [PHASE_DECISION],
      legal(env) {
        if (env.state.phase !== 'DFPh' || slReturned(env)) return [];
        const byTarget = new Map<LocId, PieceId[]>();
        for (const unit of Object.keys(env.state.pieces).sort())
          for (const target of slTrack(env, unit)) if (!returnIllegal(env, unit, target)) byTarget.set(target, [...(byTarget.get(target) ?? []), unit]);
        // A hex where every mover already stands needs no return: it is fired at as it is.
        return [...byTarget]
          .filter(([target, units]) => units.some((u) => hexOfLoc(target) !== (env.state.pieces[u]!.loc as { hex: string }).hex))
          .sort(([a], [b]) => (a < b ? -1 : 1))
          .map(([target, units]) => ({ type: 'sl.return' as const, target, units }));
      },
      validate(env, a) {
        if (env.state.phase !== 'DFPh') return 'Only in the Defensive Fire Phase (SL 16.1)';
        if (slReturned(env)) return 'Resolve or cancel the fire at the units already returned first (SL 16.3)';
        if (!a.units.length || new Set(a.units).size !== a.units.length) return 'Name each returned unit once';
        for (const u of a.units) {
          const why = returnIllegal(env, u, a.target);
          if (why) return why;
        }
        return null;
      },
      resolve(ctx, a) {
        ctx.emit('sl.movers.returned', { target: a.target, from: Object.fromEntries(a.units.map((u) => [u, ctx.state.pieces[u]!.loc])) });
        ctx.popDecision();
        askPhaseOwner(ctx, phaseOwner(ctx));
      },
    });
    r.action<Action>({
      type: 'sl.restore',
      decisionKinds: [PHASE_DECISION],
      // Never listed: random play would return and restore the same units for ever.
      validate: (env) => (slReturned(env) ? null : 'No units are returned to a target hex'),
      resolve(ctx) {
        restore(ctx);
        ctx.popDecision();
        askPhaseOwner(ctx, phaseOwner(ctx));
      },
    });

    r.contribute({
      id: 'sl.fire.returnedOnly',
      query: 'fire.illegal',
      layer: 0,
      ref: 'SL 16.3',
      apply(v, { decl }, env) {
        const t = slReturned(env)?.target;
        return v ?? (t && decl.target !== t ? `Units are returned to ${t}: fire there, or send them back first (SL 16.3)` : null);
      },
    });
    r.contribute({
      id: 'sl.drm.movedInOpen',
      query: 'fire.unitDrm',
      ref: 'SL 16.5, 16.6',
      label: `${MOVED_IN_OPEN_DRM} moved in the open`,
      when: ({ attack, unit }, env) => movedInOpen(env, attack, unit),
      apply: (v) => v + MOVED_IN_OPEN_DRM,
    });
    r.procedure<ResolveFireFn>(FP.resolve, (next) => (ctx, decl, mode, opts) => {
      const out = next!(ctx, decl, mode, opts);
      restore(ctx);
      return out;
    });

    r.on<{ phase: string }>({
      id: 'sl.defensiveFire.end',
      event: 'turn.phaseEnded',
      handler(ctx, ev) {
        if (ev.payload.phase !== 'DFPh') return;
        restore(ctx);
        if (ctx.state.ext[TRACKS]) ctx.emit('sl.tracks', { tracks: null });
      },
    });
  },
};
