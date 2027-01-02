import assert from 'node:assert/strict';
import { checkedSubmit } from './events.mjs';

export const combatHooks = {
  'cc.units': [],
  'cc.across': [],
  'cc.attackIllegal': ['sl.cc.leaders'],
  'cc.defensiveGroup': ['sl.cc.alone'],
  'cc.leaderBound': ['sl.cc.leaderFree'],
  'cc.attackFp': ['sk1.cc.pinned-half', 'sl.cc.lmg', 'sl.cc.leader.cc.attackFp'],
  'cc.defenseFp': ['sl.cc.leader.cc.defenseFp'],
};

const mover = 'ru.9.0.ru.628.7';
const squads = ['ge.0.0.ge.467.1', 'ge.0.0.ge.467.2', 'ge.0.1.ge.467.1'];
const leader = 'ge.0.2.ge.L91.1';
const guns = squads.slice(0, 2).map(id => id + '.sw1');
const personnel = [...squads, leader, mover];
const hex = '1F5';

function checkDecision(engine, s, declared) {
  const d = engine.currentDecision(s);
  const defender = declared !== undefined;
  assert.deepEqual([s.turn,s.phase,s.attacker,s.sides], [1,'CCPh','ru',['ge','ru']]);
  assert.deepEqual(s.decisions, [d]);
  assert.deepEqual([d.id,d.owner,d.kind,d.data.hex,d.data.ambusher],
    [defender ? 'd187' : 'd183',defender ? 'ge' : 'ru','ccDeclare',hex,null]);
  const cc = s.ext['sk1.cc'];
  assert.equal(cc.hex, hex);
  assert.equal(cc.step, defender ? 'simultaneous-defender' : 'simultaneous-attacker');
  assert.deepEqual(cc.declared, defender ? {ru:declared} : {});
  assert.deepEqual([cc.attacked,cc.passed,cc.pending,cc.ambusher], [[],[],[],null]);
  const here = Object.values(s.pieces).filter(p => p.loc.hex === hex);
  assert.deepEqual(here.map(p => p.id), personnel);
  for (const p of here) {
    const ru = p.id === mover;
    assert.equal(p.side, ru ? 'ru' : 'ge');
    assert.equal(p.defId, ru ? 'ru.628' : p.id === leader ? 'ge.L91' : 'ge.467');
    assert.deepEqual(p.tags, ru ? {force:9,moved:true,advancedInto:hex} :
      p.id === leader ? {force:0,slCcWithSquads:true} : {force:0});
    assert.deepEqual(p.loc, {kind:'hex',hex});
  }
  const arms = Object.values(s.pieces).filter(p => personnel.includes(p.loc.by));
  assert.deepEqual(arms.map(p => [p.id,p.defId,p.side,p.loc,p.tags]),
    guns.map((id,i) => [id,'ge.LMG','ge',{kind:'held',by:squads[i]},{}]));
}

function nextTurn(s) {
  assert.deepEqual([s.turn,s.phase,s.attacker], [1,'RPh','ge']);
  assert.deepEqual(s.decisions.map(d => [d.owner,d.kind]), [['ge','phase']]);
  assert(!s.result);
}

function resolved(engine, state, action) {
  const {events,state:after} = checkedSubmit(engine, state, action);
  nextTurn(after);
  const dice = events.filter(e => e.type === 'dice.rolled').map(e => e.payload.dice);
  const losses = events.filter(e => e.type === 'piece.eliminated').map(e => e.payload.id);
  const fights = events.filter(e => e.type === 'sk1.cc.attack').map(e => e.payload);
  assert.equal(dice.length, fights.length);
  for (const id of personnel) {
    assert.deepEqual(after.pieces[id].loc, losses.includes(id) ? {kind:'eliminated'} : {kind:'hex',hex});
  }
  const rolls = fights.map(({hex,side,attack,odds,drm,dr,kill,result,fp},i) => {
    assert.equal(fp.attack.length, 1);
    assert.equal(fp.defense.length, 1);
    assert.deepEqual(attack, {attackers:[fp.attack[0][0]],targets:[fp.defense[0][0]]});
    assert.equal(dice[i][0] + dice[i][1], dr);
    return {hex,side,attacker:fp.attack[0][0],target:fp.defense[0][0],
      power:fp.attack[0][1],defense:fp.defense[0][1],odds,drm,kill,result,dice:dice[i]};
  });
  return {rolls,losses};
}

export function observeCombat(engine, state, command) {
  const act = (s,a) => command(engine,s,a);
  const submit = (s,a) => {
    const out = checkedSubmit(engine, s, act(s,a));
    assert(!out.events.some(e => e.type === 'dice.rolled' || e.type === 'piece.eliminated'));
    return out.state;
  };
  const origin = state.pieces[mover].loc.hex;
  const via = '1F4';
  let s = submit(state,{type:'move.start',units:[mover]});
  s = submit(s,{type:'move.step',to:via});
  s = submit(s,{type:'move.end'});
  for (const phase of ['MPh','DFPh','AFPh']) {
    assert.equal(s.phase, phase);
    s = submit(s,{type:'endPhase'});
  }
  assert.equal(s.phase, 'APh');
  s = submit(s,{type:'advance',units:[mover],to:hex});
  s = submit(s,{type:'endPhase'});
  checkDecision(engine,s);
  const before = JSON.stringify(s);
  const declaration = attacks => ({type:'cc.declare',attacks});
  const pass = declaration([]);
  let declined = false;
  let offered = 0;
  let current = s;
  for (const side of ['ru','ge']) {
    const a = act(current, pass);
    const listed = engine.legalActions(current, side, ['cc.declare']).find(a => !a.attacks.length);
    if (listed) {
      assert.deepEqual(listed, a);
      offered++;
    }
    const error = engine.validate(current, a);
    if (error !== null) {
      assert.throws(() => checkedSubmit(engine, current, a), e => e.message === error);
      break;
    }
    if (side === 'ru') {
      current = submit(current, pass);
      checkDecision(engine,current,[]);
    } else {
      assert.deepEqual(resolved(engine,current,a), {rolls:[],losses:[]});
      declined = true;
    }
  }
  assert.equal(JSON.stringify(s), before);
  const attack = (id,target) => ({attackers:[id],targets:[target]});
  const first = [attack(mover,squads[2])];
  const reply = submit(s,declaration(first));
  checkDecision(engine,reply,first);
  const attempts = [];
  for (const a of squads) for (const b of squads) {
    if (a === b) continue;
    const cmd = act(reply, declaration([attack(a,mover),attack(b,mover)]));
    const error = engine.validate(reply,cmd);
    if (error === null) checkedSubmit(engine, reply,cmd);
    else assert.throws(() => checkedSubmit(engine, reply,cmd), e => e.message === error);
    attempts.push({first:a,second:b,error});
  }
  const duel = resolved(engine,reply,act(reply,declaration([attack(squads[2],mover)])));
  return {origin,via,hex,mover,squads,leader,guns,declined,offered,attempts,...duel};
}
