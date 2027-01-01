import { describe, expect, it } from 'vitest';
import type { GameEvent } from '@asl/engine';
import { slReturned } from '@asl/rules';
import { DEMO_SQUAD_LEADER_SCENARIO, SQUAD_LEADER_1, newGame, playRandom } from '../src';

/** Whole games of the Squad Leader demo, both sides at random: they end, replay alike, and never use an ASL-only rule. */
describe('the Squad Leader demo', () => {
  const games = ['sl-1', 'sl-2', 'sl-3', 'sl-4'].map((seed) => {
    const events: GameEvent[] = [];
    let strayed = 0;
    const g = playRandom(DEMO_SQUAD_LEADER_SCENARIO, seed, {
      onStep: (s, es) => {
        events.push(...es);
        if (s.phase !== 'DFPh' && slReturned({ state: s } as never)) strayed++;
        if (s.decisions.some((d) => d.kind === 'firstFire')) strayed++;
      },
    });
    return { seed, events, strayed, ...g };
  });

  it('plays to a result with no First Fire, pin or unit left in a hex it was returned to', () => {
    for (const g of games) {
      expect(g.state.result, g.seed).toBeTruthy();
      expect(g.strayed, g.seed).toBe(0);
      expect(Object.values(g.state.pieces).some((p) => p.tags['pinned'] || p.tags['wounds']), g.seed).toBe(false);
    }
    expect(games.some((g) => g.events.some((e) => e.type === 'sl.movers.returned'))).toBe(true);
  });

  it('replays to the same position', () => {
    const g = games[0]!;
    const { engine, state } = newGame(DEMO_SQUAD_LEADER_SCENARIO, g.seed, { los: 'grid' });
    expect(g.actions.reduce((s, a) => engine.submit(s, a).state, state)).toEqual(g.state);
  });
});

describe('Squad Leader scenario 1, The Guards Counterattack', () => {
  it('sets up, plays to a result and replays alike', () => {
    for (const seed of ['guards-1', 'guards-2']) {
      const g = playRandom(SQUAD_LEADER_1, seed);
      expect(g.state.result, seed).toBeTruthy();
      const { engine, state } = newGame(SQUAD_LEADER_1, seed, { los: 'grid' });
      expect(g.actions.reduce((s, a) => engine.submit(s, a).state, state)).toEqual(g.state);
    }
  }, 120_000);

  it('fields 13 German squads against 9 Russian squads and 12 Guards', () => {
    const { state } = newGame(SQUAD_LEADER_1, 'ob');
    const count = (def: string) => Object.values(state.pieces).filter((p) => p.defId === def).length;
    expect(['ge.467', 'ru.447', 'ru.628', 'ru.L102'].map(count)).toEqual([13, 9, 12, 1]);
  });
});
