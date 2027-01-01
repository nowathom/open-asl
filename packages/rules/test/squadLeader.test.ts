import { describe, expect, it } from 'vitest';
import type { Engine, GameState } from '@asl/engine';
import { SL_BERSERK, chargeSteps, penetrated, piecesModule, sk1CoreModules, slCoreModules, slReturned, slTrack, turnModule, type IftResult } from '../src';
import { act, makeEngine, playTo, type PieceSpec } from './fixtures';

const MODULES = [piecesModule, turnModule, ...sk1CoreModules, ...slCoreModules];
const ift = (result: IftResult) => ({ tables: { ift: () => result } });
/** Americans move (the attacker), Germans defend. */
const setup = (pieces: PieceSpec[], opts: Partial<Parameters<typeof makeEngine>[0]> = {}) => makeEngine({ modules: MODULES, startPhase: 'MPh', pieces, ...opts });

/** An American squad walks yI4 - yJ4 - yK5 in the open, then the American ends his MPh. */
function walked(opts: Partial<Parameters<typeof makeEngine>[0]> = {}, more: PieceSpec[] = []) {
  const { engine, state } = setup(
    [{ id: 'a1', def: 'am.666', side: 'am', hex: 'yI4' }, { id: 'g1', def: 'ge.467', side: 'ge', hex: 'yM5' }, { id: 'g2', def: 'ge.467', side: 'ge', hex: 'yM6' }, ...more],
    opts,
  );
  let s = act(engine, state, { type: 'move.start', units: ['a1'] }).state;
  for (const to of ['yJ4', 'yK5']) {
    s = act(engine, s, { type: 'move.step', to }).state;
    // SL 4.4: nobody fires during the Movement Phase.
    expect(engine.currentDecision(s)).toMatchObject({ kind: 'phase', owner: 'am' });
  }
  s = act(engine, s, { type: 'move.end' }).state;
  s = act(engine, s, { type: 'endPhase' }).state;
  expect(s.phase).toBe('DFPh');
  return { engine, s };
}
const hexOf = (s: GameState, id: string) => (s.pieces[id]!.loc as { hex?: string }).hex;
const fire = (engine: Engine, s: GameState, units: string[], target: string) => act(engine, s, { type: 'fire', decl: { units, sw: [], target } });
const results = (step: ReturnType<typeof act>) => step.events.filter((e) => e.type === 'sk1.fire.result').map((e) => e.payload as { unit: string; finalDr: number });

describe('Squad Leader Defensive Fire (SL 4.4, 16)', () => {
  it('fires at a mover in a hex it crossed, at -2 in the open, and sends the survivor back', () => {
    const { engine, s: s0 } = walked({ ...ift({ kind: 'none' }), dice: [3, 4] });
    expect(slTrack(engine.env(s0), 'a1')).toEqual(['yJ4', 'yK5']);
    const back = act(engine, s0, { type: 'sl.return', target: 'yJ4', units: ['a1'] }).state;
    expect(hexOf(back, 'a1')).toBe('yJ4');
    // SL 16.3: the fire goes to the hex the mover was returned to.
    expect(() => fire(engine, back, ['g1'], 'yK5')).toThrow();
    const shot = fire(engine, back, ['g1'], 'yJ4');
    expect(results(shot)).toMatchObject([{ unit: 'a1', finalDr: 5 }]);
    expect(hexOf(shot.state, 'a1')).toBe('yK5');
    expect(slReturned(engine.env(shot.state))).toBeUndefined();
    // Another defender may still fire at it, in another hex (SL 16.3); the one that fired may not (SL 8.2).
    expect(() => fire(engine, shot.state, ['g1'], 'yK5')).toThrow();
    expect(act(engine, shot.state, { type: 'sl.return', target: 'yJ4', units: ['a1'] }).state.pieces['a1']!.loc).toMatchObject({ hex: 'yJ4' });
  });

  it('leaves a mover that breaks in the hex where it was hit', () => {
    // The attack DR, then the Morale Check: 6+6 fails.
    const { engine, s } = walked({ ...ift({ kind: 'NMC' }), dice: [3, 4, 6, 6] });
    const shot = fire(engine, act(engine, s, { type: 'sl.return', target: 'yJ4', units: ['a1'] }).state, ['g1'], 'yJ4').state;
    expect(shot.pieces['a1']!.tags['broken']).toBe(true);
    expect(hexOf(shot, 'a1')).toBe('yJ4');
    // It broke there, so it cannot be returned anywhere else, and play goes on.
    expect(() => act(engine, shot, { type: 'sl.return', target: 'yK5', units: ['a1'] })).toThrow();
    expect(playTo(engine, shot, 'ge', 'MPh').attacker).toBe('ge');
  });

  it('gives the -2 only to the units that moved (SL 16.6)', () => {
    const { engine, s } = walked({ ...ift({ kind: 'none' }), dice: [3, 4] }, [{ id: 'a2', def: 'am.666', side: 'am', hex: 'yK5' }]);
    const shot = fire(engine, s, ['g1'], 'yK5');
    expect(Object.fromEntries(results(shot).map((r) => [r.unit, r.finalDr]))).toEqual({ a1: 5, a2: 7 });
  });

  it('gives no -2 in cover (SL 16.5)', () => {
    const { engine, s } = walked({ ...ift({ kind: 'none' }), dice: [3, 4], terrain: { yK5: { terrain: 'building-stone' } } });
    const at = results(fire(engine, s, ['g1'], 'yK5'))[0]!.finalDr;
    expect(at).toBe(10);
  });

  it('does not return a unit to the hex it started in or to one it never entered (SL 16.4)', () => {
    const { engine, s } = walked();
    for (const target of ['yI4', 'yK4']) expect(() => act(engine, s, { type: 'sl.return', target, units: ['a1'] })).toThrow();
  });

  it('sends returned units back when the defender cancels or ends the phase, and forgets the tracks', () => {
    const { engine, s } = walked();
    const back = act(engine, s, { type: 'sl.return', target: 'yJ4', units: ['a1'] }).state;
    expect(hexOf(act(engine, back, { type: 'sl.restore' }).state, 'a1')).toBe('yK5');
    const ended = act(engine, back, { type: 'endPhase' }).state;
    expect(hexOf(ended, 'a1')).toBe('yK5');
    expect(slTrack(engine.env(ended), 'a1')).toEqual([]);
  });
});

describe('Squad Leader fire and morale', () => {
  const stack: PieceSpec[] = [
    { id: 'a1', def: 'am.666', side: 'am', hex: 'yK5' },
    { id: 'a2', def: 'am.666', side: 'am', hex: 'yK5' },
    { id: 'g1', def: 'ge.467', side: 'ge', hex: 'yM5' },
  ];
  const shoot = (pieces: PieceSpec[], opts: Partial<Parameters<typeof makeEngine>[0]>) => {
    const { engine, state } = setup(pieces, { startPhase: 'DFPh', ...opts });
    return fire(engine, state, ['g1'], 'yK5');
  };

  it('eliminates every unit in the hex on a KIA (SL 8.8)', () => {
    const { state } = shoot(stack, { ...ift({ kind: 'KIA', n: 1 }), dice: [1, 1] });
    expect(['a1', 'a2'].map((u) => state.pieces[u]!.loc.kind)).toEqual(['eliminated', 'eliminated']);
  });

  it('passes on exactly the morale with no pin, and eliminates a broken unit that fails (SL 12.3, 13.6)', () => {
    const pieces = stack.map((p) => (p.id === 'a2' ? { ...p, tags: { broken: true } } : p));
    const { state } = shoot(pieces, { ...ift({ kind: 'NMC' }), dice: [3, 4, 3, 3, 6, 6] });
    expect(state.pieces['a1']!.tags['pinned']).toBeUndefined();
    expect(state.pieces['a1']!.tags['broken']).toBeUndefined();
    expect(state.pieces['a2']!.loc.kind).toBe('eliminated');
  });

  it('makes the stack of a leader who breaks check a second time (SL 12.22)', () => {
    const pieces: PieceSpec[] = [stack[0]!, stack[2]!, { id: 'ldr', def: 'am.L91', side: 'am', hex: 'yK5' }];
    // Attack; the leader fails; the squad passes the combat check, then fails the one his loss causes.
    const { state, events } = shoot(pieces, { ...ift({ kind: 'NMC' }), dice: [3, 4, 6, 6, 1, 1, 6, 6] });
    expect(events.filter((e) => e.type === 'sk1.check').map((e) => (e.payload as { unit: string }).unit)).toEqual(['ldr', 'a1', 'a1']);
    expect(state.pieces['a1']!.tags['broken']).toBe(true);
    expect(state.pieces['ldr']!.tags['broken']).toBe(true);
  });

  it('halves Advancing Fire only for units that moved (SL 4.5, 9.3)', () => {
    const fp = (moved: boolean) => {
      const { engine, state } = setup([{ id: 'a1', def: 'am.666', side: 'am', hex: 'yK5', ...(moved ? { tags: { moved: true } } : {}) }, stack[2]!], { startPhase: 'AFPh', ...ift({ kind: 'none' }), dice: [3, 4] });
      const e = fire(engine, state, ['a1'], 'yM5').events.find((x) => x.type === 'sk1.fire.attack')!;
      return (e.payload as { fp: number }).fp;
    };
    expect([fp(false), fp(true)]).toEqual([6, 3]);
  });

  it('has no Double Time and no Assault Movement', () => {
    const { engine, state } = setup(stack);
    for (const how of [{ doubleTime: true }, { assault: true }]) expect(() => act(engine, state, { type: 'move.start', units: ['a1'], ...how })).toThrow();
  });
});

describe('Squad Leader rally (SL 14)', () => {
  const broken = { broken: true };
  const rph = (pieces: PieceSpec[], dice: number[] = []) => setup(pieces, { startPhase: 'RPh', dice });
  const squad: PieceSpec = { id: 'a1', def: 'am.666', side: 'am', hex: 'yK5', tags: broken };
  const enemy: PieceSpec = { id: 'g1', def: 'ge.467', side: 'ge', hex: 'yA1' };

  it('needs an unbroken leader for a squad', () => {
    const alone = rph([squad, enemy]);
    expect(() => act(alone.engine, alone.state, { type: 'rally.selfRally', unit: 'a1' })).toThrow();
    const led = rph([squad, enemy, { id: 'l1', def: 'am.L91', side: 'am', hex: 'yK5' }], [3, 4]);
    const s = act(led.engine, led.state, { type: 'rally.rally', leader: 'l1', unit: 'a1' }).state;
    expect(s.pieces['a1']!.tags['broken']).toBeFalsy();
  });

  it('a 12 eliminates a broken leader and the rest of his hex checks (SL 18.3)', () => {
    const { engine, state } = rph([squad, enemy, { id: 'l1', def: 'am.L91', side: 'am', hex: 'yK5', tags: broken }], [6, 6, 6, 5]);
    const s = act(engine, state, { type: 'rally.selfRally', unit: 'l1' }).state;
    expect(s.pieces['l1']!.loc.kind).toBe('eliminated');
    expect(s.pieces['a1']!.loc.kind).toBe('eliminated');
  });

  it('takes every DM marker off at the end of the Rally Phase (SL 14.6)', () => {
    const { engine, state } = rph([{ ...squad, tags: { broken: true, dm: true } }, { ...enemy, hex: 'yL5' }]);
    let s = act(engine, state, { type: 'endPhase' }).state;
    s = act(engine, s, { type: 'endPhase' }).state;
    expect(s.phase).not.toBe('RPh');
    expect(s.pieces['a1']!.tags['dm']).toBeFalsy();
  });
});

describe('Squad Leader movement, stacking and advance (SL 4.7, 5, 6)', () => {
  const far: PieceSpec = { id: 'g1', def: 'ge.467', side: 'ge', hex: 'yA1' };
  const squads = (n: number, hex: string, from = 0): PieceSpec[] => Array.from({ length: n }, (_, i) => ({ id: `a${from + i + 1}`, def: 'am.666', side: 'am', hex }));

  it('spends half a MF along a road and gives no road bonus (SL 5.52)', () => {
    const { engine, state } = setup([...squads(1, 'yK5'), far], { roadHexsides: [['yK5', 'yK6']] });
    const env = engine.env(state);
    const cost = (to: string, viaRoad: boolean) => env.query('move.cost', { unit: 'a1', from: 'yK5', to, viaRoad }, 1);
    expect([cost('yK6', true), cost('yK4', false)]).toEqual([0.5, 1]);
    const s = act(engine, act(engine, state, { type: 'move.start', units: ['a1'] }).state, { type: 'move.step', to: 'yK6' }).state;
    expect(s.pieces['a1']!.loc).toMatchObject({ hex: 'yK6' });
  });

  it('lets a stack pass through a full hex but not end its move there (SL 6.1, 6.3)', () => {
    const { engine, state } = setup([...squads(3, 'yK6'), ...squads(1, 'yK5', 3), far]);
    const s = act(engine, act(engine, state, { type: 'move.start', units: ['a4'] }).state, { type: 'move.step', to: 'yK6' }).state;
    expect(() => act(engine, s, { type: 'move.end' })).toThrow(/SL 6/);
    const on = act(engine, s, { type: 'move.step', to: 'yK7' }).state;
    expect(hexOf(act(engine, on, { type: 'move.end' }).state, 'a4')).toBe('yK7');
  });

  it('refuses an advance into a full hex, and exhausts nobody into costly terrain', () => {
    const { engine, state } = setup([...squads(3, 'yK6'), ...squads(1, 'yK5', 3), far], { startPhase: 'APh', terrain: { yK4: { terrain: 'building-stone' } } });
    expect(() => act(engine, state, { type: 'advance', units: ['a4'], to: 'yK6' })).toThrow(/Stacking/);
    const s = act(engine, state, { type: 'advance', units: ['a4'], to: 'yK4' }).state;
    expect(hexOf(s, 'a4')).toBe('yK4');
    expect(s.pieces['a4']!.tags['cx']).toBeFalsy();
  });

  it('bars a weapon of 4 PP carried in the Movement Phase from Advancing Fire (SL 5.74)', () => {
    const mmg = (id: string, by: string): PieceSpec => ({ id, def: 'ge.MMG', side: 'am', heldBy: by });
    const { engine, state } = setup([...squads(2, 'yK5'), mmg('m1', 'a1'), mmg('m2', 'a2'), { ...far, hex: 'yK9' }], ift({ kind: 'none' }));
    let s = act(engine, act(engine, state, { type: 'move.start', units: ['a1'] }).state, { type: 'move.step', to: 'yK6' }).state;
    s = act(engine, s, { type: 'move.end' }).state;
    s = playTo(engine, s, 'am', 'AFPh');
    const shoot = (u: string, w: string) => act(engine, s, { type: 'fire', decl: { units: [u], sw: [w], target: 'yK9' } });
    expect(() => shoot('a1', 'm1')).toThrow();
    expect(() => shoot('a2', 'm2')).not.toThrow();
  });
});

describe('Squad Leader rout (SL 13.2, 13.4)', () => {
  const broken: PieceSpec = { id: 'a1', def: 'am.666', side: 'am', hex: 'yK5', tags: { broken: true, dm: true } };
  const rout = (terrain: Record<string, { terrain: string }>, enemy: string, tags = {}) =>
    setup([broken, { id: 'g1', def: 'ge.467', side: 'ge', hex: enemy, tags }], { startPhase: 'RtPh', terrain: terrain as never });

  it('goes by the shortest way to the nearest cover and stops there (SL 13.43, 13.44)', () => {
    const { engine, state } = rout({ yK8: { terrain: 'building-stone' }, yK1: { terrain: 'woods' } }, 'yA1');
    let s = state;
    for (const to of ['yK6', 'yK7', 'yK8']) {
      const steps = engine.legalActions(s, 'am').filter((a) => a.type === 'rout.step');
      expect(steps.map((a) => (a as unknown as { to: string }).to)).toEqual([to]);
      s = engine.submit(s, steps[0]!).state;
    }
    expect(engine.legalActions(s, 'am').some((a) => a.type === 'rout.step')).toBe(false);
    expect(hexOf(s, 'a1')).toBe('yK8');
  });

  it('eliminates a unit whose only way crosses open ground an enemy squad covers (SL 13.42)', () => {
    const { engine, state } = rout({ yK8: { terrain: 'building-stone' } }, 'yM5');
    expect(engine.legalActions(state, 'am').some((a) => a.type === 'rout.step')).toBe(false);
    expect(playTo(engine, state, 'am', 'APh').pieces['a1']!.loc.kind).toBe('eliminated');
  });

  it('stays in cover away from the enemy, but not beside even a broken one (SL 13.2)', () => {
    const cover = { yK5: { terrain: 'building-stone' }, yK3: { terrain: 'building-stone' } };
    const need = (enemy: string, tags = {}) => {
      const { engine, state } = rout(cover, enemy, tags);
      return engine.env(state).query('rout.requirement', { unit: 'a1' }, undefined);
    };
    expect(need('yK9')).toBeNull();
    expect(need('yK6', { broken: true })).toMatchObject({ kind: 'adjacent', enemy: 'g1' });
  });
});

describe('Squad Leader Close Combat (SL 20)', () => {
  const at = (id: string, def: string, side: string, tags = {}): PieceSpec => ({ id, def, side, hex: 'yK5', tags });
  const cc = (pieces: PieceSpec[], dice: number[] = []) => {
    const { engine, state } = setup(pieces, { startPhase: 'CCPh', dice });
    return { engine, state: act(engine, state, { type: 'cc.chooseHex', hex: 'yK5' }).state };
  };
  const attack = (attackers: string[], targets: string[]) => ({ type: 'cc.declare', attacks: [{ attackers, targets }] });

  it('eliminates on the Kill Number itself, with no Ambush and no reduction (SL 20.3)', () => {
    // 6 against 4 is 1-1 in the stub table: one under its Kill Number, or exactly on it, is the same elimination.
    const kill = setup([at('a1', 'am.666', 'am'), at('g1', 'ge.467', 'ge')]).engine;
    const number = (kill as unknown as { statics: { tables: { ccKill: (o: string) => number } } }).statics.tables.ccKill('3:2');
    const low = Math.floor(number / 2);
    const { engine, state } = cc([at('a1', 'am.666', 'am'), at('g1', 'ge.467', 'ge')], [low, number - low]);
    expect(engine.currentDecision(state)).toMatchObject({ kind: 'ccDeclare' });
    let s = act(engine, state, attack(['a1'], ['g1'])).state;
    s = act(engine, s, { type: 'cc.declare', attacks: [] }).state;
    expect(s.pieces['g1']!.loc.kind).toBe('eliminated');
    expect(Object.values(s.pieces)).toHaveLength(2);
  });

  it('adds a LMG to the attack only, and gives a leader beside his squad no firepower (SL 20.5, 20.72)', () => {
    const { engine, state } = cc([at('a1', 'am.666', 'am'), at('al', 'am.L91', 'am'), { id: 'm1', def: 'ge.LMG', side: 'am', heldBy: 'a1' }, at('g1', 'ge.467', 'ge')]);
    const env = engine.env(state);
    const fp = (q: 'cc.attackFp' | 'cc.defenseFp', unit: string, base: number) => env.query(q, { unit } as never, base);
    expect(fp('cc.attackFp', 'a1', 6) - fp('cc.defenseFp', 'a1', 6)).toBe(3);
    expect(fp('cc.attackFp', 'al', 1)).toBe(0);
  });

  it('keeps leaders safe beside their squads, and loses them with the last one (SL 20.7, 20.71)', () => {
    const { engine, state } = cc([at('a1', 'am.666', 'am'), at('a2', 'am.666', 'am'), at('g1', 'ge.467', 'ge'), at('gl', 'ge.L91', 'ge')], [1, 1]);
    expect(() => act(engine, state, attack(['a1'], ['gl']))).toThrow(/SL 20.7/);
    let s = act(engine, state, attack(['a1', 'a2'], ['g1'])).state;
    s = act(engine, s, { type: 'cc.declare', attacks: [] }).state;
    expect(['g1', 'gl'].map((u) => s.pieces[u]!.loc.kind)).toEqual(['eliminated', 'eliminated']);
  });

  it('eliminates broken units in the hex outright (SL 20.9)', () => {
    const { state } = cc([at('a1', 'am.666', 'am'), at('g1', 'ge.467', 'ge', { broken: true })]);
    expect(state.pieces['g1']!.loc.kind).toBe('eliminated');
  });
});

describe('Squad Leader machine guns (SL 17)', () => {
  const line: PieceSpec[] = [
    { id: 'g1', def: 'ge.467', side: 'ge', hex: 'yK2' },
    { id: 'm1', def: 'ge.MMG', side: 'ge', heldBy: 'g1' },
    { id: 'a1', def: 'am.666', side: 'am', hex: 'yK3' },
    { id: 'a2', def: 'am.666', side: 'am', hex: 'yK4' },
    { id: 'a3', def: 'am.666', side: 'am', hex: 'yK6' },
    { id: 'g2', def: 'ge.467', side: 'ge', hex: 'yK7' },
  ];
  const shot = (terrain = {}, pieces = line, dice = [3, 4]) => {
    const { engine, state } = setup(pieces, { startPhase: 'DFPh', ...ift({ kind: 'none' }), dice, terrain });
    const sw = pieces.filter((p) => p.heldBy).map((p) => p.id);
    return act(engine, state, { type: 'fire', decl: { units: ['g1'], sw, target: 'yK4' } });
  };
  const attacks = (step: ReturnType<typeof act>) => step.events.filter((e) => e.type === 'sk1.fire.attack').map((e) => e.payload as { attack: { target: string }; fp: number; dr: number[]; penetration?: boolean });

  it('fires with one dice roll through every occupied hex on the line, friend or foe beyond the target (SL 17.5, 17.6)', () => {
    const all = attacks(shot());
    expect(all.map((a) => [a.attack.target, a.penetration ?? false])).toEqual([['yK4', false], ['yK3', true], ['yK6', true], ['yK7', true]]);
    expect(new Set(all.map((a) => a.dr.join()))).toEqual(new Set(['3,4']));
    // Only the gun penetrates: 5 FP of the 9.
    expect(all.map((a) => a.fp)).toEqual([9, 5, 5, 5]);
  });

  it('stops at a building or woods (SL 2.8)', () => {
    const targets = (terrain: object) => attacks(shot(terrain)).map((a) => a.attack.target);
    expect(targets({ yK4: { terrain: 'building-stone' } })).toEqual(['yK4', 'yK3']);
    expect(targets({ yK6: { terrain: 'building-stone' } })).toEqual(['yK4', 'yK3', 'yK6']);
  });

  it('is lost between levels and beyond a wall (SL 2.8, 17.5)', () => {
    const targets = (opts: object) => {
      const { engine, state } = setup(line, { startPhase: 'DFPh', ...ift({ kind: 'none' }), dice: [3, 4], ...opts });
      return attacks(act(engine, state, { type: 'fire', decl: { units: ['g1'], sw: ['m1'], target: 'yK4' } })).map((a) => a.attack.target);
    };
    expect(targets({ hexsideTerrain: [{ a: 'yK4', b: 'yK5', kind: 'wall' }] })).toEqual(['yK4', 'yK3']);
    expect(targets({ terrain: { yK2: { terrain: 'open', elevation: 1 } } })).toEqual(['yK4']);
  });

  it('reaches no more hexes than the printed firepower', () => {
    const lmg = line.map((p) => (p.id === 'm1' ? { ...p, def: 'ru.LMG' } : p));
    expect(attacks(shot({}, lmg)).map((a) => a.attack.target)).toEqual(['yK4', 'yK3']);
    const { engine, state } = setup(line, { startPhase: 'DFPh' });
    expect(penetrated(engine.env(state), { mode: 'final', side: 'ge', target: 'yK4', targets: [], parts: [] } as never).size).toBe(0);
  });

  it('fires two LMGs beside the squad\'s own firepower, but not two heavier guns (SL 17.1, 17.2)', () => {
    const pair = (def: string): PieceSpec[] => [line[0]!, line[3]!, { id: 'm1', def, side: 'ge', heldBy: 'g1' }, { id: 'm2', def, side: 'ge', heldBy: 'g1' }];
    expect(attacks(shot({}, pair('ge.LMG')))[0]!.fp).toBe(10);
    expect(() => shot({}, pair('ge.MMG'))).toThrow();
  });
});

describe('Squad Leader weapon destruction (SL 17.8)', () => {
  const pieces: PieceSpec[] = [
    { id: 'a1', def: 'am.666', side: 'am', hex: 'yK5' },
    { id: 'm1', def: 'ge.LMG', side: 'am', heldBy: 'a1' },
    { id: 'm2', def: 'ge.LMG', side: 'am', heldBy: 'a1' },
    { id: 'g1', def: 'ge.467', side: 'ge', hex: 'yK8' },
    { id: 'm3', def: 'ge.LMG', side: 'ge', heldBy: 'g1' },
  ];

  it.each(['PFPh', 'MPh', 'AFPh', 'APh'])('costs nothing and keeps the phase going (%s)', (phase) => {
    const { engine, state } = setup(pieces, { startPhase: phase, ...ift({ kind: 'none' }), dice: [3, 4] });
    let s = act(engine, state, { type: 'sw.destroy', sw: 'm1' }).state;
    s = act(engine, s, { type: 'sw.destroy', sw: 'm2' }).state;
    expect(['m1', 'm2'].map((w) => s.pieces[w]!.loc.kind)).toEqual(['eliminated', 'eliminated']);
    expect(engine.currentDecision(s)).toMatchObject({ kind: 'phase', owner: 'am' });
    if (phase === 'PFPh') expect(() => fire(engine, s, ['a1'], 'yK8')).not.toThrow();
    if (phase === 'MPh') expect(() => act(engine, s, { type: 'move.start', units: ['a1'] })).not.toThrow();
  });

  it('is not for the other player turn', () => {
    const { engine, state } = setup(pieces, { startPhase: 'DFPh' });
    expect(() => act(engine, state, { type: 'sw.destroy', sw: 'm3' })).toThrow(/SL 17.8/);
  });
});

describe('Squad Leader berserk Russians (SL 18.4, 18.5)', () => {
  const ru = (id: string, def: string, tags = {}): PieceSpec => ({ id, def, side: 'am', hex: 'yK5', tags });
  const enemy: PieceSpec = { id: 'g1', def: 'ge.467', side: 'ge', hex: 'yK9' };
  const shoot = (pieces: PieceSpec[], dice: number[]) => {
    const { engine, state } = setup([...pieces, enemy], { startPhase: 'DFPh', ...ift({ kind: 'NMC' }), dice });
    return fire(engine, state, ['g1'], 'yK5').state;
  };

  it('an original 2 on the Morale Check from enemy fire sends a Russian berserk, and nobody else', () => {
    const s = shoot([ru('r1', 'ru.447', { broken: true, dm: true })], [3, 4, 1, 1]);
    expect(s.pieces['r1']!.tags[SL_BERSERK]).toBe(true);
    expect(s.pieces['r1']!.tags['broken']).toBeFalsy();
    expect(shoot([ru('r1', 'am.666')], [3, 4, 1, 1]).pieces['r1']!.tags[SL_BERSERK]).toBeFalsy();
    expect(shoot([ru('r1', 'ru.447')], [3, 4, 1, 2]).pieces['r1']!.tags[SL_BERSERK]).toBeFalsy();
  });

  it('a berserk leader carries a squad that passes at Morale less 4, his modifier helping', () => {
    // Attack, the leader's check, then the squad's roll to join: 4 - 1 against 7 - 4. Berserk, it takes no check of its own.
    const join = (dice: number[]) => shoot([ru('rl', 'ru.L91'), ru('r1', 'ru.447')], [3, 4, 1, 1, ...dice]).pieces['r1']!.tags;
    expect(join([2, 2])[SL_BERSERK]).toBe(true);
    expect(join([2, 3, 3, 3])[SL_BERSERK]).toBeFalsy();
  });

  it('must charge the nearest enemy in LOS by the shortest way before the phase ends (SL 18.42)', () => {
    const { engine, state } = setup([ru('r1', 'ru.447', { [SL_BERSERK]: true }), enemy, { ...enemy, id: 'g2', hex: 'yA1' }]);
    expect(chargeSteps(engine.env(state), 'r1')).toEqual(['yK6']);
    expect(() => act(engine, state, { type: 'endPhase' })).toThrow(/SL 18.42/);
    let s = act(engine, state, { type: 'move.start', units: ['r1'] }).state;
    expect(() => act(engine, s, { type: 'move.step', to: 'yK4' })).toThrow(/SL 18.42/);
    for (const to of ['yK6', 'yK7', 'yK8']) {
      s = act(engine, s, { type: 'move.step', to }).state;
      if (to !== 'yK8') expect(() => act(engine, s, { type: 'move.end' })).toThrow(/SL 18.42/);
    }
    s = act(engine, act(engine, s, { type: 'move.end' }).state, { type: 'endPhase' }).state;
    expect(s.phase).not.toBe('MPh');
  });

  it('may not Prep Fire, and has 6 MF, or 8 with a berserk leader (SL 18.43)', () => {
    const mad = { [SL_BERSERK]: true };
    const { engine, state } = setup([ru('r1', 'ru.447', mad), ru('rl', 'ru.L91', mad), enemy], { startPhase: 'PFPh' });
    expect(() => fire(engine, state, ['r1'], 'yK9')).toThrow(/SL 18.42/);
    const mf = (unit: string, stack: string[]) => engine.env(state).query('unit.mf', { unit, stack, doubleTime: false } as never, 0);
    expect([mf('r1', ['r1']), mf('r1', ['r1', 'rl']), mf('rl', ['rl'])]).toEqual([6, 8, 8]);
  });
});
