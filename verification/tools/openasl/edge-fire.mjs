import assert from 'node:assert/strict';
import { checkedSubmit } from './events.mjs';

export function observeEdgeFire(engine, opening, command, {cubeLine, buildAttack, hasLos, penetrated}) {
  let state = opening;
  const ended = [];
  const moves = [];
  function play(action) {
    const order = command(engine, state, action);
    const {events, state:after} = checkedSubmit(engine, state, order);
    for (const e of events) {
      if (e.type === 'turn.phaseEnded') ended.push({...e.payload, owner:null});
      if (action.type !== 'fire') assert.notEqual(e.type, 'dice.rolled');
    }
    state = after;
    return events;
  }

  function reach(turn, attacker, phase) {
    for (let i=0; state.turn !== turn || state.attacker !== attacker || state.phase !== phase; i++) {
      assert(i < 18);
      assert.equal(engine.currentDecision(state).kind, 'phase');
      play({type:'endPhase'});
    }
  }

  reach(1, 'ge', 'MPh');
  function move(unit, ...steps) {
    const {turn,attacker} = state;
    const origin = state.pieces[unit].loc.hex;
    play({type:'move.start',units:[unit]});
    const ticks = [];
    for (const to of steps) {
      play({type:'move.step',to});
      assert.equal(state.pieces[unit].loc.hex, to);
      ticks.push(state.ext['sk1.move'].spent[unit]*2);
    }
    play({type:'move.end'});
    moves.push({turn,attacker,unit,origin,steps,ticks});
  }
  move('ge.1.1.ge.467.1','1K4','1J3');
  move('ge.1.0.ge.467.2','1K4','1K3');
  move('ge.1.0.ge.467.1','1K4');
  reach(2, 'ru', 'PFPh');
  const before = state;
  const gun = 'ru.6.0.ru.447.1.sw1';
  const decl = {units:[],sw:[gun],target:'1K4'};
  const events = play({type:'fire',decl});
  const entries = kind => events.filter(e => e.type === kind).map(e => e.payload);
  const rolls = entries('dice.rolled').map(e => e.dice);
  const attacks = entries('sk1.fire.attack').map(e => {
    assert.deepEqual(e.attack.parts, [gun]);
    assert.deepEqual(e.from, ['1J2']);
    assert.deepEqual(e.dr, rolls[0]);
    return {target:e.attack.target,fp:e.fp,column:e.column,drm:e.drm,secondary:!!e.penetration};
  });
  const results = entries('sk1.fire.result').map(({unit,result,finalDr}) =>
    ({unit,kind:result.kind,n:result.n,finalDr}));
  const env = engine.env(before);
  const {map} = engine.statics;
  const a = map.hex('1J2').cube;
  const b = map.hex('1K4').cube;
  const distance = map.distance('1J2','1K4');
  const shot = buildAttack(env,decl,'prep','ru');
  const [part] = shot.parts;
  assert.equal(shot.parts.length, 1);
  assert.equal(part.dist, distance);
  assert.equal(distance, 2);
  assert.equal(part.range, 10);
  const k = Math.ceil(2*part.range/distance);
  const {hexes,alt} = cubeLine(a,{q:a.q+(b.q-a.q)*k, r:a.r+(b.r-a.r)*k, s:a.s+(b.s-a.s)*k});
  assert.deepEqual([hexes[1],alt[1],hexes[2]], [map.hex('1J3').cube,map.hex('1K3').cube,b]);
  assert.deepEqual(shot.targets,['ge.1.0.ge.467.1']);
  for (const h of ['1J3','1K3','1K4']) {
    assert(hasLos(env,'1J2',h));
    assert.equal(map.hex(h).elevation ?? 0, 0);
    assert.equal(map.hex(h).terrain, h === '1K4' ? 'building-stone' : 'open');
    const people = Object.values(before.pieces).filter(p => p.loc.kind === 'hex' && p.loc.hex === h);
    assert.deepEqual(people.map(p => p.side), ['ge']);
    if (h !== '1K4') assert.equal(map.distance('1J2',h),1);
  }
  const targets = [...penetrated(env,shot).entries()];
  assert.deepEqual(targets.map(([h]) => h), attacks.filter(a => a.secondary).map(a => a.target));
  assert(targets.every(([,parts]) => parts.length === 1 && parts[0].dist === distance));
  return {moves,ended,gun,attacks,results,rolls,next:engine.currentDecision(state).kind};
}
