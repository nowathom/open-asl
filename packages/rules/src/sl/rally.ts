import type { RuleModule } from '@asl/engine';
import { byId, personnelAt } from '../common/pieces';
import { locOf } from '../common/location';
import { P as MP, eliminate, type CasualtyFn, type CheckGroupFn } from '../sk1/morale';
import { RP, type FieldPromotionFn } from '../sk1/rally';
import { ROUT_START_SIDE, type RoutStartSideFn } from '../sk1/rout';
import { moveState } from '../sk1/moveState';
import { T, hasDm, inMelee, isBroken, mmc, pieceOf, setTags, smc, sw } from '../sk1/status';

/** On a broken unit that was not fired on: a DM marker the rout gives it comes off with the phase (SL 14.6). */
const NOT_FIRED_ON = 'slNotFiredOn';
/** Where the moving player has the floor between his own actions, and so may destroy a weapon (SL 17.8). */
const DESTROY_PHASES: ReadonlySet<string> = new Set(['PFPh', 'MPh', 'AFPh', 'APh']);

/** Squad Leader rally, the Desperation Morale it turns on, and a routing squad's MF. */
export const slRallyModule: RuleModule = {
  id: 'sl.rally',
  ref: 'SL 13.3, 14, 18.2, 18.3',
  summary: 'Squads rally only with an unbroken leader; no cover or self-rally modifier; DM lasts one Rally Phase.',
  requires: ['sk1.rally', 'sk1.rout', 'sk1.morale', 'sl.morale'],
  install(r) {
    r.contribute({
      id: 'sl.rally.needsLeader',
      query: 'rally.selfIllegal',
      ref: 'SL 14.1, 14.3',
      when: ({ unit }, env) => !!mmc(env, pieceOf(env, unit)),
      apply: (v) => v ?? 'A broken squad rallies only with an unbroken leader in its hex (SL 14.1)',
    });
    r.suppress({ id: 'sl.rally.noCover', query: 'rally.drm', target: 'sk1.rally.cover', ref: 'SL 14.2' });
    r.suppress({ id: 'sl.rally.noSelf', query: 'rally.drm', target: 'sk1.rally.self', ref: 'SL 14.3' });
    r.procedure<FieldPromotionFn>(RP.fieldPromotion, () => () => null);

    // A 12 eliminates; a leader lost to one makes everyone else in the hex take a plain Morale Check (SL 18.3).
    r.procedure<CasualtyFn>(MP.casualtyReduce, () => (ctx, unit, reason) => {
      const p = pieceOf(ctx, unit);
      const at = locOf(ctx.state, p);
      const others = at && ctx.state.phase === 'RPh' && smc(ctx, p) ? personnelAt(ctx, at, p.side).filter((x) => x.id !== unit).sort(byId).map((x) => x.id) : [];
      eliminate(ctx, unit, reason);
      if (others.length) ctx.proc<CheckGroupFn>(MP.checkGroup)(ctx, others, { kind: 'MC', mod: 0, reason: `leader ${unit} lost` });
      return 'eliminated';
    });

    // The owner has no choice about DM: every marker comes off at the end of the Rally Phase (SL 14.6).
    r.contribute({ id: 'sl.rally.noDmChoice', query: 'rally.dmPersists', ref: 'SL 14.6', apply: () => 'Every DM marker comes off at the end of the Rally Phase (SL 14.6)' });
    r.on<{ phase: string }>({
      id: 'sl.rally.dmEnds',
      event: 'turn.phaseEnded',
      handler(ctx, ev) {
        const { phase } = ev.payload;
        if (phase !== 'RPh' && phase !== 'RtPh') return;
        for (const p of Object.values(ctx.state.pieces).sort(byId)) {
          if (phase === 'RPh' ? hasDm(p) : p.tags[NOT_FIRED_ON]) setTags(ctx, p.id, { [T.dm]: null, [NOT_FIRED_ON]: null });
        }
      },
    });
    r.procedure<RoutStartSideFn>(ROUT_START_SIDE, (next) => (ctx, side) => {
      for (const p of Object.values(ctx.state.pieces).filter((x) => x.side === side && isBroken(x) && !hasDm(x)).sort(byId)) setTags(ctx, p.id, { [NOT_FIRED_ON]: true });
      next!(ctx, side);
    });

    r.contribute({
      id: 'sl.rout.mf',
      query: 'rout.mf',
      layer: 100,
      ref: 'SL 13.3',
      when: ({ unit }, env) => {
        const p = pieceOf(env, unit);
        const at = locOf(env.state, p);
        return !!mmc(env, p) && !(at && personnelAt(env, at, p.side).some((x) => smc(env, x)));
      },
      apply: (v) => Math.min(v, 4),
    });
    // "At no cost to its own fire or movement abilities during any phase of its own player turn" (SL 17.8).
    r.contribute({ id: 'sl.sw.destroyFree', query: 'sw.destroyIsUse', layer: 900, ref: 'SL 17.8', apply: () => false });
    r.contribute({
      id: 'sl.sw.destroy',
      query: 'sw.destroyIllegal',
      layer: 900,
      ref: 'SL 17.8',
      apply(_v, { sw: id, side }, env) {
        const w = env.state.pieces[id];
        if (!w || !sw(env, w) || w.loc.kind !== 'held' || w.side !== side) return 'Not a support weapon of yours';
        const holder = pieceOf(env, w.loc.by);
        if (side !== env.state.attacker || !DESTROY_PHASES.has(env.state.phase)) return 'Support weapons are destroyed in your own player turn (SL 17.8)';
        if (moveState(env)) return 'End the move first';
        if (isBroken(holder)) return 'Only an unbroken unit may destroy a support weapon (SL 17.8)';
        return inMelee(env, locOf(env.state, holder)) ? 'A unit in Close Combat may not destroy a support weapon (SL 17.8)' : null;
      },
    });
    r.contribute({ id: 'sl.repair', query: 'sw.repairNumber', layer: 900, ref: 'SL 18.2', apply: (v) => (v === null ? null : 1) });
  },
};
