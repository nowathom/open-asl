import { describe, expect, it } from 'vitest';
import { COUNTERS, SL_TABLES, SQUAD_LEADER_1, newGame } from '../src';

/** Spot values of the 1977 charts (SL 10.3, 20.3), and the shape both tables must have. */
describe('the Squad Leader tables', () => {
  it('read as the printed charts', () => {
    expect(SL_TABLES.ift(36, 7)).toEqual({ kind: 'KIA' });
    expect(SL_TABLES.ift(36, 8)).toEqual({ kind: 'MC', n: 4 });
    expect(SL_TABLES.ift(4, 7)).toEqual({ kind: 'none' });
    expect(SL_TABLES.ift(4, 5)).toEqual({ kind: 'MC', n: 1 });
    expect(SL_TABLES.ift(1, 15)).toEqual({ kind: 'none' });
    expect(['<1:4', '1:1', '8:1'].map((o) => SL_TABLES.ccKill(o))).toEqual([2, 5, 11]);
  });

  it('never get better for the target with more firepower or a lower roll', () => {
    const weight = (c: number, dr: number) => {
      const r = SL_TABLES.ift(c, dr);
      return r.kind === 'KIA' ? 99 : r.kind === 'MC' ? 1 + r.n! : r.kind === 'NMC' ? 1 : 0;
    };
    const cols = [...SL_TABLES.iftColumns];
    for (const [i, c] of cols.entries())
      for (let dr = 1; dr <= 16; dr++) {
        expect(weight(c, dr)).toBeGreaterThanOrEqual(weight(c, dr + 1));
        if (i) expect(weight(c, dr)).toBeGreaterThanOrEqual(weight(cols[i - 1]!, dr));
      }
  });

  it('gives the Germans the card\'s ten LMGs, and leaves the Starter Kit counters alone', () => {
    const { engine, state } = newGame(SQUAD_LEADER_1, 'ob');
    const count = (def: string) => Object.values(state.pieces).filter((p) => p.defId === def).length;
    expect(['ge.LMG', 'ge.MMG', 'ge.HMG', 'ru.L80'].map(count)).toEqual([8, 1, 1, 1]);
    const own = (engine as unknown as { statics: { counters: typeof COUNTERS } }).statics.counters['ge.LMG'] as { fp: number };
    expect(own.fp).toBe(2);
    const all = Object.values((engine as unknown as { statics: { counters: Record<string, { kind: string }> } }).statics.counters).filter((d) => ['squad', 'leader', 'sw'].includes(d.kind));
    expect(all.some((d) => 'smoke' in d || 'rof' in d || 'elrReplacement' in d || 'reducesTo' in d)).toBe(false);
    expect((COUNTERS['ge.LMG'] as { fp: number }).fp).toBe(3);
  });
});
