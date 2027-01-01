import type { Ctx, PieceId, RuleModule } from '@asl/engine';
import { byId, personnelAt } from '../common/pieces';
import { locOf } from '../common/location';
import { P, eliminate, type CheckGroupFn, type CheckOutcome, type CheckUnitFn, type FlushFn, type UnitFn } from '../sk1/morale';
import { T, isBroken, pieceOf, setTags, smc } from '../sk1/status';
import { goBerserk, isSlBerserk, mayGoBerserk } from './berserk';

/** How the reason of a Morale Check called for by enemy fire begins (SL 18.4). */
export const ENEMY_FIRE = 'IFT';

/** The best leadership modifier an unbroken leader stacked with `unit` gives it; never his own (SL 12.4, 15.5-15.7). */
function leadershipFor(ctx: Ctx, unit: PieceId): number {
  const p = pieceOf(ctx, unit);
  const at = locOf(ctx.state, p);
  if (!at) return 0;
  const ratings = personnelAt(ctx, at, p.side).flatMap((x) => {
    const leader = x.id === unit || isBroken(x) ? null : smc(ctx, x);
    return leader ? [leader.leadership] : [];
  });
  return ratings.length ? Math.min(...ratings) : 0;
}

/** Squad Leader morale: pass, or break; a broken unit that fails is eliminated. No pin, ELR, wound or Casualty Reduction. */
export const slMoraleModule: RuleModule = {
  id: 'sl.morale',
  ref: 'SL 12, 13.6',
  summary: 'Morale Checks break or eliminate; a leader who fails makes his stack check again.',
  requires: ['sk1.morale'],
  install(r) {
    r.procedure<UnitFn>(P.pin, () => () => {});
    // A leader's loss is answered inside the group check (SL 12.22), so the Starter Kit's queued checks are dropped.
    r.procedure<FlushFn>(P.flushLeaderLoss, () => (ctx) => {
      ctx.emit('sk1.leaderLoss.cleared', {});
    });

    r.procedure<CheckUnitFn>(P.checkUnit, () => (ctx, unit, opts): CheckOutcome => {
      // Only a pin follows from a Pin Task Check, and there is no pinning.
      if (opts.kind === 'PTC') return 'passed';
      // SL 18.41: a berserk unit takes no Morale Check.
      if (isSlBerserk(ctx, unit)) return 'passed';
      const p = pieceOf(ctx, unit);
      const wasBroken = isBroken(p);
      const morale = ctx.query('unit.morale', { unit, check: opts.reason }, 0);
      const leaderDrm = opts.leaderDrm ?? 0;
      const roll = ctx.roll(`${opts.reason}: MC for ${unit}`);
      const final = roll.total + opts.mod + leaderDrm;
      const berserk = roll.total === 2 && opts.reason.startsWith(ENEMY_FIRE) && mayGoBerserk(ctx, unit);
      const outcome: CheckOutcome = berserk || final <= morale ? 'passed' : wasBroken ? 'eliminated' : 'broken';
      const signed = (n: number) => `${n > 0 ? '+' : ''}${n}`;
      ctx.emit('sk1.check', {
        unit,
        kind: 'MC',
        dr: roll.total,
        final,
        target: morale,
        outcome,
        reason: opts.reason,
        drm: final - roll.total,
        explain: [...(opts.mod ? [{ id: 'mc.mod', label: `${signed(opts.mod)} MC` }] : []), ...(leaderDrm ? [{ id: 'mc.leader', label: `${signed(leaderDrm)} leader` }] : [])],
      });
      if (berserk) goBerserk(ctx, unit);
      else if (outcome === 'eliminated') eliminate(ctx, unit, `${opts.reason}: failed MC while broken`);
      else if (outcome === 'broken') setTags(ctx, unit, { [T.broken]: true, [T.dm]: true });
      return outcome;
    });

    r.procedure<CheckGroupFn>(P.checkGroup, () => (ctx, units, opts) => {
      const out: Record<PieceId, CheckOutcome> = {};
      const rank = (id: PieceId) => smc(ctx, pieceOf(ctx, id))?.leadership ?? Infinity;
      // Leaders first (SL 8.8, 12.21), the best of them before the others.
      const leadersFirst = (ids: PieceId[]) => [...ids].sort((a, b) => (rank(a) === rank(b) ? (a < b ? -1 : 1) : rank(a) - rank(b)));
      const owed: { by: PieceId; others: PieceId[] }[] = [];
      const run = (ids: PieceId[], mod: number, reason: string) => {
        for (const id of leadersFirst(ids)) {
          const p = ctx.state.pieces[id];
          if (!p || p.loc.kind === 'eliminated') continue;
          const at = locOf(ctx.state, p);
          const result = ctx.proc<CheckUnitFn>(P.checkUnit)(ctx, id, { ...opts, mod, reason, leaderDrm: leadershipFor(ctx, id) });
          // The first outcome is the attack's own; a later check only ever makes it worse.
          if (out[id] === undefined || result !== 'passed') out[id] = result;
          if (result !== 'passed' && at && smc(ctx, p)) owed.push({ by: id, others: personnelAt(ctx, at, p.side).filter((x) => x.id !== id).sort(byId).map((x) => x.id) });
        }
      };
      run(units, opts.mod, opts.reason);
      // Each leader's failure is a plain "M" check for the rest of his stack, after the combat check (SL 12.22). It ends:
      // a leader can fail only twice, breaking and then eliminated.
      for (let next = owed.shift(); next; next = owed.shift()) run(next.others, 0, `leader ${next.by} failed`);
      return out;
    });
  },
};
