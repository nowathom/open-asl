import type { Ctx, PieceId, QueryEnv, RuleModule } from '@asl/engine';
import { byId, personnelAt, swHeldBy } from '../common/pieces';
import { locOf, type LocId } from '../common/location';
import { CCP, ccNextArrange, ccStateOf, type CcApplyOutcomeFn, type CcAttack, type CcFn } from '../sk1/closeCombat';
import { eliminate } from '../sk1/morale';
import { T, isBroken, mmc, pieceOf, setTags, smc, sw } from '../sk1/status';

/** On a leader who began the Close Combat Phase with friendly squads in his hex (SL 20.71, 20.72). */
const WITH_SQUADS = 'slCcWithSquads';
/** SL 17.1: a squad fires two LMGs at most beside its own firepower. */
const MAX_LMGS = 2;

const squadsAt = (env: QueryEnv, hex: LocId, side: string) => personnelAt(env, hex, side).filter((p) => mmc(env, p));
/** Whether `unit` is a leader fighting beside squads of his own, and so without a firepower of his own (SL 20.72). */
const ledSquads = (env: QueryEnv, unit: PieceId): boolean => {
  const p = pieceOf(env, unit);
  const at = locOf(env.state, p);
  return !!smc(env, p) && (p.tags[WITH_SQUADS] === true || (!!at && squadsAt(env, at, p.side).length > 0));
};
/** The firepower the LMGs of an attacking squad add (SL 20.5). */
const lmgFp = (env: QueryEnv, unit: PieceId): number =>
  swHeldBy(env.state, unit)
    .filter((w) => sw(env, w)?.type === 'LMG' && !w.tags[T.malf])
    .slice(0, MAX_LMGS)
    .reduce((n, w) => n + sw(env, w)!.fp, 0);

/** Squad Leader Close Combat: simultaneous odds attacks, the Kill Number or less eliminating all attacked. */
export const slCloseCombatModule: RuleModule = {
  id: 'sl.closeCombat',
  ref: 'SL 20',
  summary: 'Close Combat without Ambush: LMGs attack, leaders modify and share the fate of their squads.',
  requires: ['sk1.cc', 'sl.rally'],
  install(r) {
    r.contribute({ id: 'sl.cc.noAmbush', query: 'cc.ambushPossible', layer: 900, ref: 'SL 20.2', apply: () => false });
    r.contribute({ id: 'sl.cc.leaderFree', query: 'cc.leaderBound', layer: 900, ref: 'SL 20.6', apply: () => false });
    r.contribute({ id: 'sl.cc.alone', query: 'cc.defensiveGroup', layer: 900, ref: 'SL 20.4, 20.7', apply: (_v, { unit }) => [unit] });

    r.contribute({
      id: 'sl.cc.lmg',
      query: 'cc.attackFp',
      ref: 'SL 20.5',
      when: ({ unit }, env) => !!mmc(env, pieceOf(env, unit)),
      apply: (v, { unit }, env) => v + lmgFp(env, unit),
    });
    r.contribute({
      id: 'sl.cc.lmgNote',
      query: 'cc.fpNote',
      ref: 'SL 20.5',
      when: ({ unit, attacking }, env) => attacking && !!mmc(env, pieceOf(env, unit)) && lmgFp(env, unit) > 0,
      apply: (_v, { unit }, env) => `+${lmgFp(env, unit)} LMG, in attack only`,
    });
    for (const query of ['cc.attackFp', 'cc.defenseFp'] as const)
      r.contribute({ id: `sl.cc.leader.${query}`, query, layer: 900, ref: 'SL 20.72', when: ({ unit }, env) => ledSquads(env, unit), apply: () => 0 });
    r.contribute({
      id: 'sl.cc.loneLeader',
      query: 'cc.drm',
      ref: 'SL 20.72',
      label: 'leadership',
      when: ({ attackers }, env) => attackers.every((a) => smc(env, pieceOf(env, a))),
      apply: (v, { attackers }, env) => v + Math.min(...attackers.map((a) => smc(env, pieceOf(env, a))!.leadership)),
    });

    r.contribute({
      id: 'sl.cc.leaders',
      query: 'cc.attackIllegal',
      ref: 'SL 20.7, 20.72',
      apply(v, { attack }, env) {
        if (v) return v;
        const spared = attack.targets.find((t) => ledSquads(env, t));
        if (spared) return `${spared} may be attacked only when he began the phase without squads (SL 20.7)`;
        return attack.attackers.every((a) => ledSquads(env, a)) ? 'A leader beside his squads has no firepower of his own (SL 20.72)' : null;
      },
    });
    r.contribute({
      id: 'sl.cc.options',
      query: 'cc.options',
      ref: 'SL 20.4',
      apply(options, _c, env) {
        // The Starter Kit offers "everyone at everyone": leaders beside squads are no targets, so offer the squads
        // together, then each on its own.
        return options.flatMap((o): CcAttack[] => {
          const targets = o.targets.filter((t) => !ledSquads(env, t));
          if (!targets.length) return [];
          return [{ ...o, targets }, ...(targets.length > 1 ? targets.map((t) => ({ ...o, targets: [t] })) : [])];
        });
      },
    });

    // "If the Kill Number or lower is rolled the attacked units are eliminated" (SL 20.3).
    r.procedure<CcApplyOutcomeFn>(CCP.applyOutcome, (next) => (ctx, out) => next!(ctx, { ...out, killed: [...out.killed, ...out.reduced].sort(), reduced: [] }));

    r.procedure<CcFn>(CCP.startLocation, () => (ctx) => {
      const st = ccStateOf(ctx)!;
      const hex = st.hex!;
      for (const p of personnelAt(ctx, hex).filter(isBroken).sort(byId)) eliminate(ctx, p.id, 'broken in Close Combat (SL 20.9)');
      const left = personnelAt(ctx, hex);
      for (const p of left.filter((x) => smc(ctx, x)).sort(byId)) if (squadsAt(ctx, hex, p.side).length) setTags(ctx, p.id, { [WITH_SQUADS]: true });
      if (new Set(left.map((p) => p.side)).size < 2) return ctx.proc<CcFn>(CCP.endLocation)(ctx);
      // Leaders need no placing on a squad: each may join any one attack (SL 20.6).
      ctx.emit('sk1.cc.state', { state: { ...st, arranged: [...ctx.state.sides] } });
      ccNextArrange(ctx);
    });
    r.procedure<CcFn>(CCP.endLocation, (next) => (ctx: Ctx) => {
      const hex = ccStateOf(ctx)!.hex!;
      for (const p of personnelAt(ctx, hex).filter((x) => x.tags[WITH_SQUADS]).sort(byId)) {
        setTags(ctx, p.id, { [WITH_SQUADS]: null });
        if (!squadsAt(ctx, hex, p.side).length) eliminate(ctx, p.id, 'lost with his squads in Close Combat (SL 20.71)');
      }
      next!(ctx);
    });
  },
};
