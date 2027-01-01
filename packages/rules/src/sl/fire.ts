import type { PieceId, QueryEnv, RuleModule } from '@asl/engine';
import { FP, type ApplyResultFn } from '../sk1/fire';
import { P as MP, eliminate, type CheckGroupFn } from '../sk1/morale';
import { T, hasDm, isBroken, pieceOf, setTags, sw } from '../sk1/status';
import { statics, swHeldBy } from '../common/pieces';
import { ENEMY_FIRE } from './morale';

const allLmgs = (env: QueryEnv, ids: PieceId[]) => ids.every((id) => env.state.pieces[id] !== undefined && sw(env, env.state.pieces[id]!)?.type === 'LMG');

/**
 * Squad Leader fire combat on the 1977 Infantry Fire Table: a KIA eliminates every unit in the hex (SL 8.8), a number or
 * an M is a Morale Check for each.
 */
export const slFireModule: RuleModule = {
  id: 'sl.fire',
  ref: 'SL 8-10',
  summary: 'One fire per Player Turn, no ROF or cowering, KIA eliminates the whole hex.',
  requires: ['sk1.fire', 'sk1.fire.results', 'sk1.morale'],
  install(r) {
    r.contribute({
      id: 'sl.mg.ownFp',
      query: 'fire.swForfeitsOwnFp',
      layer: 900,
      ref: 'SL 17.1, 17.2',
      // One MG, or two LMGs, beside its own firepower; any other two in its place.
      apply: (_v, { unit, held }, env) => held > 1 && !allLmgs(env, swHeldBy(env.state, unit).map((w) => w.id)),
    });
    r.contribute({ id: 'sl.mg.lmgPair', query: 'fire.swPairFree', layer: 900, ref: 'SL 17.1', apply: (_v, { sw: ids }, env) => allLmgs(env, ids) });
    r.contribute({ id: 'sl.noRof', query: 'sw.rof', layer: 900, ref: 'SL 8.2', apply: () => 0 });
    r.contribute({ id: 'sl.noCowering', query: 'fire.cowerShift', layer: 900, ref: 'SL 10', apply: () => 0 });
    r.contribute({ id: 'sl.noAssaultFire', query: 'unit.assaultFire', layer: 900, ref: 'SL 9', apply: () => false });
    // Nobody fires twice in a Player Turn; a machine gun's penetrating fire is the same shot (SL 8.2, 17.5).
    r.suppress({ id: 'sl.fp.noSecondShot', query: 'fire.partFp', target: 'sk1.fp.subsequent', ref: 'SL 8.2, 17.5' });
    r.suppress({
      id: 'sl.fp.stationaryFull',
      query: 'fire.partFp',
      target: 'sk1.fp.advancing',
      ref: 'SL 4.5, 9.3',
      when: ({ part }, env) => pieceOf(env, part.firer).tags[T.moved] !== true,
    });

    r.procedure<ApplyResultFn>(FP.applyResult, () => (ctx, attack, column, baseFinal, out) => {
      const groups = new Map<number, string[]>();
      for (const unit of attack.targets) {
        const p = ctx.state.pieces[unit];
        if (!p || p.loc.kind === 'eliminated') continue;
        // Any fire of a factor or more, whatever its effect, makes a broken unit rally at Desperation Morale (SL 14.6).
        if (isBroken(p) && !hasDm(p)) setTags(ctx, unit, { [T.dm]: true });
        const drm = ctx.query('fire.unitDrm', { attack, unit }, 0);
        groups.set(drm, [...(groups.get(drm) ?? []), unit]);
      }
      const checks = new Map<number, string[]>();
      for (const [drm, units] of [...groups].sort(([a], [b]) => a - b)) {
        const finalDr = baseFinal + drm;
        const result = statics(ctx).tables.ift(column, finalDr);
        for (const unit of units) {
          out[unit] = result;
          ctx.emit('sk1.fire.result', { unit, result, finalDr, ...(drm ? { drm, explain: [{ id: 'sl.unitDrm', label: `${drm} moved in the open` }] } : {}) });
          if (result.kind === 'KIA') eliminate(ctx, unit, 'IFT KIA');
          else if (result.kind === 'NMC' || result.kind === 'MC') {
            const mod = result.kind === 'NMC' ? 0 : (result.n ?? 0);
            checks.set(mod, [...(checks.get(mod) ?? []), unit]);
          }
        }
      }
      const check = ctx.proc<CheckGroupFn>(MP.checkGroup);
      for (const [mod, units] of [...checks].sort(([a], [b]) => b - a)) {
        // Penetrating fire may fall on the firer's own side (SL 17.6).
        const cause = pieceOf(ctx, units[0]!).side === attack.side ? 'friendly fire' : ENEMY_FIRE;
        check(ctx, units, { kind: 'MC', mod, reason: `${cause} ${mod ? `${mod}MC` : 'NMC'}` });
      }
    });
  },
};
