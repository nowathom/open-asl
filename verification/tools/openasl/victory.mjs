import assert from 'node:assert/strict';
import { checkedSubmit } from './events.mjs';

export const victoryHooks = {
  'game.winner': ['sk1.vc.winner'],
  'vc.drawBreak': [],
  'control.smcGains': [],
  'control.gains': [],
  'control.denies': [],
  'control.adjust': [],
};

export function observeVictory(engine, start, command) {
  const {map,scenario} = engine.statics;
  const [vc] = scenario.victory;
  assert.equal(scenario.victory.length, 1);
  assert.equal(vc.kind, 'any');
  assert.equal(vc.side, 'ru');
  const [swing,ratio] = vc.of;
  assert.equal(vc.of.length, 2);
  assert.deepEqual([swing.kind,swing.side,swing.margin], ['controlSwing','ru',2]);
  assert.deepEqual([ratio.kind,ratio.side,ratio.ratio,ratio.measure], ['squadRatio','ru',3,'squads']);
  const objectives = [...swing.taken, ...swing.held].map(id => ({
    id, side: swing.taken.includes(id) ? 'ge' : 'ru',
    sites: [...map.hexes()].filter(h => h.buildingId === id).map(h => h.id),
  }));

  const ownership = (s) => objectives.map(o => s.ext['sk1.control'].buildings[o.id]);
  assert.deepEqual(ownership(start), objectives.map(o => o.side));
  const inside = (s, o) => Object.values(s.pieces).filter(p =>
    p.loc.kind === 'hex' && o.sites.includes(p.loc.hex));
  const before = JSON.stringify(start);
  function trial(left, right) {
    let state = start;
    const ended = [];
    const moves = [];
    const arrivals = [];
    const play = action => {
      const current = engine.currentDecision(state);
      assert.equal(current.kind, 'phase');
      const result = checkedSubmit(engine, state,command(engine,state,action));
      for (const e of result.events) {
        if (e.type === 'turn.phaseEnded') ended.push({...e.payload,owner:null});
        assert.notEqual(e.type, 'dice.rolled');
      }
      state = result.state;
    };
    function move(unit, ...steps) {
      const {attacker,turn,phase} = state;
      assert.equal(phase, 'MPh');
      assert.equal(engine.currentDecision(state).owner, attacker);
      assert.equal(state.pieces[unit].side,attacker);
      const origin = state.pieces[unit].loc.hex;
      play({type:'move.start',units:[unit]});
      const ticks = [];
      for (const to of steps) {
        play({type:'move.step',to});
        const ms = state.ext['sk1.move'];
        assert.deepEqual(ms.units,[unit]);
        assert.equal(ms.hex,to);
        assert.equal(state.pieces[unit].loc.hex,to);
        ticks.push(ms.spent[unit]*2);
      }
      play({type:'move.end'});
      if (attacker === 'ru') {
        const objective = objectives[arrivals.length];
        assert.deepEqual(inside(state, objective).map(p => p.id), [unit]);
        assert.equal(state.pieces[unit].loc.sub, undefined);
        assert(!state.pieces[unit].loc.level);
        assert(!state.ext['sk1.move']?.bypass);
        const p = state.pieces[unit];
        assert(!p.tags.broken && !p.tags.berserk && !p.tags.slBerserk);
        assert(objective.sites.every(h => !state.hexMarkers[h]?.cc && !state.hexMarkers[h]?.melee));
        arrivals.push(state.ext['sk1.control'].buildings[objective.id]);
      }
      moves.push({turn,attacker,unit,origin,steps,ticks});
    }
    let count = 0;
    while (!state.result) {
      assert(++count <= 80);
      if (state.phase === 'MPh' && state.turn === 1 && state.attacker === 'ge') {
        for (const piece of Object.values(state.pieces)) {
          if (piece.loc.hex === '1F5') move(piece.id,'1E5');
          if (piece.loc.hex === '1K5') move(piece.id,'1K6');
        }
      }
      if (state.phase === 'MPh' && state.turn === 2 && state.attacker === 'ru') {
        for (const o of objectives.slice(0, 2)) assert.deepEqual(inside(state, o), []);
        assert.deepEqual(ownership(state), ownership(start));
        move(left,'1F4','1F5');
        move(right,'1J3','1J4');
      }
      play({type:'endPhase'});
    }
    assert.equal(state.result.reason,'scenario end');
    assert.deepEqual(state.decisions,[]);
    assert.deepEqual(ownership(state), [...arrivals, ...ownership(start).slice(2)]);
    const positions = Object.entries(state.pieces).map(([id,p]) => {
      assert.equal(p.defId, start.pieces[id].defId);
      assert.equal(p.side, start.pieces[id].side);
      assert(!p.tags.broken && !p.tags.berserk && !p.tags.slBerserk);
      if (p.loc.kind === 'held') {
        assert.deepEqual(p.loc,start.pieces[id].loc);
        return {id,hex:state.pieces[p.loc.by].loc.hex};
      }
      assert.equal(p.loc.kind,'hex');
      return {id,hex:p.loc.hex};
    });
    const answer = engine.env(state).query('game.winner',{reason:'end of game'},null);
    assert.equal(answer,state.result.winner);
    return {winner:answer,positions,ended,moves,owners:ownership(state)};
  }

  const trials = ['ru.9.1.ru.L102.1','ru.9.0.ru.628.1'].flatMap(f3 =>
    ['ru.6.1.ru.L91.1','ru.6.0.ru.447.1'].map(j2 => trial(f3,j2)));
  assert.equal(JSON.stringify(start), before);
  return {objectives,trials};
}
