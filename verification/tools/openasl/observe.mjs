// Fresh, offline sl-1 games. Every transition goes through the engine's
// public submission path, including scenarios with no dice to roll.
import assert from 'node:assert/strict';
import { checkedSubmit, recordGames } from './events.mjs';
import { createHash } from 'node:crypto';
import { observeBoard } from './board.mjs';
import { observeRoads, roadHooks } from './roads.mjs';
import { observeEdgeFire } from './edge-fire.mjs';
import { observeVictory, victoryHooks } from './victory.mjs';
import { combatHooks, observeCombat } from './combat.mjs';
import { packageDigest } from './revision.mjs';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const root = fileURLToPath(new URL('../../../', import.meta.url));
const sourceId = packageDigest(root);
const requireFork = createRequire(resolve(root, 'package.json'));
await import(pathToFileURL(requireFork.resolve('tsx')).href);
const load = path => import(pathToFileURL(resolve(root, path)).href);
const { SQUAD_LEADER_1: card } = await load('packages/content/src/scenarios/squadLeader.ts');
const { iftColumn, buildAttack, attackFp } = await load('packages/rules/src/sk1/fire.ts');
const { cubeLine } = await load('packages/engine/src/hex/geometry.ts');
const { hasLos } = await load('packages/rules/src/sk1/known.ts');
const { penetrated } = await load('packages/rules/src/sl/penetration.ts');
const { ccOdds } = await load('packages/rules/src/sk1/closeCombat.ts');
const { newGame } = await load('packages/content/src/game.ts');
const { currentId } = JSON.parse(readFileSync(resolve(root, 'runtime-archive/manifest.json'), 'utf8'));
assert.match(currentId, /^[0-9a-f]{64}$/);
const bundle = `runtime-archive/${currentId}.mjs`;
assert.equal(createHash('sha256').update(readFileSync(resolve(root, bundle))).digest('hex'), currentId);
const { create } = await load(bundle);

const seed = 'lean-check';
const homes = ['F5', 'K5', 'I7', 'M7', 'M9', 'N4', 'J2', 'M2', 'N2', 'F3'];

function command(engine, state, action) {
  const d = engine.currentDecision(state);
  return { ...action, side: d.owner, decisionId: d.id };
}

function submit(engine, state, action) {
  return checkedSubmit(engine, state, command(engine, state, action)).state;
}

function quietGame(engine, initial) {
  let state = initial;
  const decisions = [];
  const ended = [];
  const started = [];
  const winners = [];
  const pieces = JSON.stringify(initial.pieces);
  while (!state.result) {
    assert(decisions.length < 160, 'quiet game did not terminate');
    const d = engine.currentDecision(state);
    assert.equal(d.kind, 'phase');
    const {turn, attacker, phase} = state;
    decisions.push({turn,attacker,phase,owner: d.owner});
    const result = checkedSubmit(engine, state, command(engine, state, {type: 'endPhase'}));
    for (const event of result.events) {
      if (event.type === 'turn.phaseEnded') ended.push(event.payload);
      if (event.type === 'turn.phaseStarted') started.push(event.payload);
      assert.notEqual(event.type, 'dice.rolled');
    }
    state = result.state;
    assert.equal(JSON.stringify(state.pieces), pieces);
    if (result.events.some(e => e.type === 'turn.phaseEnded' && e.payload.phase === 'CCPh')) {
      winners.push(state.result?.winner ?? null);
    }
  }
  assert.equal(state.result.reason, 'scenario end');
  assert.deepEqual(state.decisions, []);
  assert.deepEqual(started, ended.slice(1));
  assert.equal(JSON.stringify(initial.pieces), pieces);
  return {decisions, ended: ended.map(m => ({...m,owner: null})), winners};
}

function checkDecision(state, id) {
  assert.deepEqual(state.decisions.map(d => [d.id,d.owner,d.kind]), [[id,'ru','phase']]);
  assert(!state.result);
}

function destruction(engine, state) {
  checkDecision(state, 'd118');
  const sw = 'ru.6.0.ru.447.1.sw1';
  const holder = 'ru.6.0.ru.447.1';
  assert.equal(state.attacker, 'ru');
  assert.equal(state.phase, 'RPh');
  assert.deepEqual(state.pieces[sw].loc, {kind: 'held', by: holder});
  assert.equal(state.pieces[holder].loc.hex, '1J2');
  const a = command(engine, state, {type: 'sw.destroy', sw});
  const error = engine.validate(state, a);
  if (error === null) {
    const after = checkedSubmit(engine, state, a).state;
    assert.equal(after.pieces[sw].loc.kind, 'eliminated');
  } else {
    assert.throws(() => checkedSubmit(engine, state, a), {name: 'RuleError', code: 'illegal', message: error});
  }
  return error;
}

function site(p) {
  const group = p.tags.force;
  const number = Number(p.id.split('.').at(-1));
  if (group === 9 && p.defId === 'ru.628') return ['F3', 'G3', 'G4', 'E4'][Math.floor((number - 1) / 3)];
  if (group === 5 && number === 4) return 'N3';
  return homes[group];
}

function deploy(make, place = site) {
  const { engine, state } = make(card, seed);
  let current = state;
  for (const side of ['ge', 'ru']) {
    assert.equal(engine.currentDecision(current).owner, side);
    const units = Object.values(state.pieces).filter(p => p.side === side && p.loc.kind !== 'held');
    const placements = Object.fromEntries(units.map(p => [p.id, '1' + place(p)]));
    current = submit(engine, current, { type: 'setup.place', placements });
  }
  return {engine,current};
}

function opening(make) {
  let {engine,current} = deploy(make);
  const quiet = quietGame(engine, current);
  const edgeFire = observeEdgeFire(engine, current, command, {cubeLine, buildAttack, hasLos, penetrated});
  const victory = observeVictory(engine, current, command);
  const destroyError = destruction(engine, current);
  for (const phase of ['RPh', 'RPh']) {
    assert.equal(current.phase, phase);
    current = submit(engine, current, { type: 'endPhase' });
  }
  assert.equal(current.phase, 'PFPh');
  const shots = prepFire(engine, current);
  const links = linkingLeader(engine, current);
  current = submit(engine, current, { type: 'endPhase' });
  assert.equal(current.phase, 'MPh');
  return { engine, current, destroyError, shots, links, quiet, victory, edgeFire };
}

function counters(engine, state) {
  return Object.values(state.pieces).map(p => {
    const d = engine.statics.counters[p.defId];
    const carrier = p.loc.kind === 'held' ? p.loc.by : null;
    const unit = carrier ? state.pieces[carrier] : p;
    const sites = card.forces[unit.tags.force].setup.hexes;
    assert.equal(unit.loc.kind, 'hex');
    return {
      id: p.id, side: p.side, sites, hex: unit.loc.hex, carrier,
      definition: p.defId, kind: d.kind, nation: d.nationality, fp: d.fp, range: d.range,
      morale: d.morale, brokenMorale: d.brokenMorale, leadership: d.leadership,
      breakdown: d.b, portage: d.pp, repair: d.repair, removeOnSix: d.removeOnRepair6,
    };
  });
}

function linkingLeader(engine, state) {
  checkDecision(state, 'd125');
  const g3 = 'ru.9.0.ru.628.4';
  const e4 = 'ru.9.0.ru.628.10';
  const leader = 'ru.9.1.ru.L102.1';
  const target = '1F5';
  const {map} = engine.statics;
  assert.deepEqual(map.neighbors('1G3'), ['1G2','1H2','1H3','1G4','1F3','1F2']);
  assert.deepEqual(map.neighbors('1E4'), ['1E3','1F3','1F4','1E5','1D4','1D3']);
  for (const [id, hex, distance] of [[g3,'1G3',3],[e4,'1E4',2],[leader,'1F3',2]]) {
    const p = state.pieces[id];
    assert.equal(p.loc.hex, hex);
    assert.equal(p.defId, id === leader ? 'ru.L102' : 'ru.628');
    assert.equal(p.side, 'ru');
    assert.deepEqual(p.tags, {force: 9});
    assert.equal(map.distance(hex, target), distance);
  }
  const fire = (units, directors) => command(engine, state, {
    type: 'fire', decl: {units, sw: [], target, ...(directors ? {directors} : {})},
  });
  const errors = [[g3,e4],[e4,g3]].map(units => {
    const a = fire(units);
    const message = engine.validate(state, a);
    if (message !== null) {
      assert.throws(() => checkedSubmit(engine, state, a), {name: 'RuleError', code: 'illegal', message});
    } else {
      checkedSubmit(engine, state, a);
    }
    return message;
  });
  const directed = engine.validate(state, fire([g3,e4], [leader]));
  const firing = engine.validate(state, fire([g3,e4,leader]));
  return {g3, e4, leader, target, errors, directed, firing};
}

function checkFire(engine, state, decl, expected) {
  const { units, sw, target } = decl;
  const env = engine.env(state);
  const carrier = 'ru.6.0.ru.447.1';
  const holder = sw.length ? carrier : units[0];
  const hex = sw.length ? '1J2' : '1F3';
  const range = sw.length ? 10 : 2;
  const dist = sw.length ? 5 : target === '1F4' ? 1 : 2;
  const pieces = sw.length ? sw : units;
  const targets = {
    '1F4': [],
    '1F5': ['ge.0.0.ge.467.1','ge.0.0.ge.467.2','ge.0.1.ge.467.1','ge.0.2.ge.L91.1'],
    '1I7': ['ge.2.0.ge.467.1','ge.2.0.ge.467.2','ge.2.0.ge.467.3','ge.2.1.ge.L92.1'],
  }[target];
  assert.equal(state.attacker, 'ru');
  assert.deepEqual(state.sides, ['ge', 'ru']);
  assert.deepEqual(state.hexMarkers, {});
  assert.deepEqual(Object.keys(state.ext).sort(), ['sk1.control','weather']);
  assert.equal(env.statics.scenario.ruleset, 'squad-leader');
  assert.deepEqual(state.pieces[holder].loc, {kind: 'hex', hex});
  assert.deepEqual(state.pieces[holder].tags, {force: sw.length ? 6 : 9});
  assert.equal(state.pieces[holder].side, 'ru');
  assert.equal(state.pieces[holder].defId, sw.length ? 'ru.447' : 'ru.628');
  assert.equal(env.statics.map.distance(hex, target), dist);
  const atTarget = Object.values(state.pieces).filter(p => p.loc.hex === target);
  assert(atTarget.every(p => p.side === 'ge'));
  assert.deepEqual(atTarget.map(p => p.id).sort(), targets);
  if (sw.length) {
    const held = Object.values(state.pieces).filter(p => p.loc.by === carrier);
    assert.deepEqual(held, [{id: sw[0], side: 'ru', defId: 'ru.MMG', loc: {kind: 'held',by: carrier}, tags: {}}]);
    assert.equal(env.statics.counters['ru.MMG'].type, 'MMG');
  }
  const attack = buildAttack(env, decl, 'prep', 'ru');
  assert.deepEqual(attack, {
    mode: 'prep', side: 'ru', target, targets, hindrance: 0,
    parts: pieces.map(piece => ({piece, firer: holder, kind: sw.length ? 'sw' : 'inherent', hex, range, dist})),
  });
  assert.equal(attackFp(env, attack), expected);
  const a = command(engine, state, {type: 'fire', decl});
  assert.equal(engine.validate(state, {...a, side: 'ge'}), "It is ru's decision");
  assert.equal(engine.validate(state, {...a, decisionId: 'd118'}), 'Action answers a stale decision');
}

function observeShot(engine,state,label,action) {
  const {units, sw, directors = [], target} = action.decl;
  const {events, state: after} = checkedSubmit(engine, state, action);
  const entries = kind => events.filter(e => e.type === kind).map(e => e.payload);
  const attacks = entries('sk1.fire.attack');
  const blocked = entries('sk1.fire.noLos');
  assert(attacks.length <= 1);
  const attack = attacks[0] ?? blocked[0];
  const parts = [...attacks, ...blocked].flatMap(a => a.attack.parts);
  assert.deepEqual(parts.sort(), [...units, ...sw].sort());
  assert.equal(attack.attack.target, target);
  if (['empty','duplicate squad','duplicate MMG'].includes(label)) {
    const expected = label === 'duplicate MMG' ? 8 : 12;
    checkFire(engine, state, action.decl, expected);
    assert.equal(attacks.length, 1);
    assert.equal(attack.fp, expected);
  }
  const results = entries('sk1.fire.result').map(({unit, result, finalDr}) =>
    ({unit, kind: result.kind, n: result.n, finalDr}));
  const dice = entries('dice.rolled').map(e => e.dice);
  assert.deepEqual(dice[0], attack.dr);
  const checks = entries('sk1.check').map(({unit, dr, outcome, explain}, i) => {
    const pair = dice[i+1];
    assert.equal(pair[0] + pair[1], dr);
    return {unit, dice: pair, outcome, led: explain.some(h => h.id === 'mc.leader')};
  });
  assert.equal(dice.length, checks.length+1);
  const marked = Object.values(after.pieces).filter(p => p.tags.fire === 'prep').map(p => p.id);
  return {
    label, units, sw, directors, target, dice: dice[0], blocked: attacks.length === 0, marked,
    lostSight: blocked.flatMap(a => a.attack.parts),
    eighths: attacks.length ? 8 * attack.fp : null, column: attack.column, drm: attack.drm,
    results, checks,
  };

}

function otherOpening(make) {
  const defender = 'ge.0.1.ge.467.1';
  const unit = 'ru.6.0.ru.447.1';
  const sw = unit + '.sw1';
  const {engine,current} = deploy(make, p => p.id === defender ? 'G6' : site(p));
  const state = submit(engine, submit(engine, current, {type:'endPhase'}), {type:'endPhase'});
  assert.equal(state.phase, 'PFPh');
  checkDecision(state, 'd126');
  const before = JSON.stringify(state);
  const target = '1G6';
  const env = engine.env(state);
  const map = env.statics.map;
  assert.equal(map.losMode, 'pixel');
  for (const id of ['1J2',target]) assert.equal(map.hex(id).elevation, undefined);
  assert.deepEqual(state.hexMarkers, {});
  const pixel = map.los('1J2',target,{});
  const offered = engine.legalActions(state, 'ru', ['fire'])
    .filter(a => a.decl.target === target && a.decl.units.includes(unit));
  const shots = offered.map(a => observeShot(engine,state,'offered',a));
  const single = command(engine,state,{type:'fire',decl:{units:[],sw:[sw],target}});
  if (engine.validate(state, single) === null) {
    shots.push(observeShot(engine,state,'J2 MMG',single));
  }
  assert.equal(before,JSON.stringify(state));
  return {counters:counters(engine,state),shots,pixel};
}

function prepFire(engine, state) {
  checkDecision(state, 'd125');
  const before = JSON.stringify(state);
  const actions = engine.legalActions(state, 'ru', ['fire']);
  const squad = 'ru.9.0.ru.628.1';
  const neighbor = 'ru.9.0.ru.628.4';
  const gun = 'ru.6.0.ru.447.1.sw1';
  const tests = [
    ['mixed', {units: [squad,neighbor], sw: [], target: '1F5'}],
    ['empty', {units: [squad], sw: [], target: '1F4'}],
    ['duplicate squad', {units: [squad,squad], sw: [], target: '1F5'}],
    ['duplicate MMG', {units: [], sw: [gun,gun], target: '1I7'}],
  ];
  const candidates = actions.map(a => ['offered',a]);
  for (const [label, decl] of tests) {
    const a = command(engine, state, {type: 'fire', decl});
    if (engine.validate(state, a) === null) candidates.push([label,a]);
  }
  const shots = candidates.map(([label,action]) => observeShot(engine,state,label,action));
  assert.equal(JSON.stringify(state), before, 'a shot changed the common opening');
  return shots;
}

function checkGuards(engine, state, open, moved, units, from, to) {
  const { map, scenario, terrain } = engine.statics;
  assert.equal(scenario.month, 10);
  assert.deepEqual(state.hexMarkers, {});
  const fromF = from === '1F3';
  checkDecision(state, 'd129');
  checkDecision(open, 'd132');
  checkDecision(moved, fromF ? 'd140' : 'd141');
  const a = command(engine, state, {type: 'move.start', units});
  assert.equal(engine.validate(state, {...a, side: 'ge'}), "It is ru's decision");
  assert.equal(engine.validate(state, {...a, decisionId: 'd118'}), 'Action answers a stale decision');
  assert.deepEqual(map.neighbors(from), fromF
    ? ['1F2','1G3','1G4','1F4','1E4','1E3']
    : ['1G2','1H2','1H3','1G4','1F3','1F2']);
  assert.equal(map.offboardHex(to), undefined);
  assert.equal(map.roadHexside(from, to), false);
  assert.equal(map.hex(to).terrain, fromF ? 'open' : 'woods');
  const cost = fromF ? 1 : 2;
  assert.equal(terrain[map.hex(to).terrain].mf, cost);
  for (const p of Object.values(state.pieces)) {
    if (p.loc.kind === 'hex') assert.notEqual(p.loc.hex, to);
    if (p.loc.kind === 'held') assert(!units.includes(p.loc.by));
  }
  for (const [at, s, spent] of [[from,open,0], [to,moved,cost]]) {
    const ms = s.ext['sk1.move'];
    assert.equal(ms.hex, at);
    assert.deepEqual(ms.units, units);
    assert.equal(ms.hexesEntered, at === from ? 0 : 1);
    assert.equal(ms.assault, false);
    assert.equal(ms.roadOnly, false);
    for (const id of units) {
      assert.equal(ms.allowance[id], 4);
      assert.equal(ms.spent[id], spent);
      assert.equal(s.pieces[id].loc.hex, at);
      assert.equal(s.pieces[id].defId, 'ru.628');
    }
  }
}

function* subsets(pieces) {
  for (let mask = 1; mask < 2 ** pieces.length; mask++) {
    yield pieces.filter((_, i) => mask & (1 << i)).map(p => p.id).sort();
  }
}

function movement(engine, state) {
  const starts = engine.legalActions(state, 'ru', ['move.start']);
  const offered = new Set(starts.map(start => [...start.units].sort().join(',')));
  const pieces = Object.values(state.pieces).filter(p => p.side === 'ru' && p.loc.kind === 'hex');
  const moves = [];
  const covered = new Set();
  for (const [origin, stack] of Object.entries(Object.groupBy(pieces, p => p.loc.hex))) {
    for (const units of subsets(stack)) {
      const key = units.join(',');
      const start = command(engine, state, {type: 'move.start', units});
      const selected = !offered.has(key);
      if (!selected) covered.add(key);
      const startError = engine.validate(state, start);
      if (!selected) assert.equal(startError, null);
      const open = startError ? null : checkedSubmit(engine, state, start).state;
      const steps = open ? engine.legalActions(open, 'ru', ['move.step']) : [];
      const neighbors = engine.statics.map.neighbors(origin);
      assert(steps.every(s => neighbors.includes(s.to)));
      for (const target of neighbors) {
        const listed = steps.some(s => s.to === target);
        const step = open && command(engine, open, {type: 'move.step', to: target});
        const error = startError ?? engine.validate(open, step);
        if (listed) assert.equal(error, null);
        const move = {
          units, origin, target, ticks: 0, released: false, stopped: false, finished: false,
          selected, listed, error,
        };
        moves.push(move);
        if (error !== null) continue;
        const moved = checkedSubmit(engine, open, step).state;
        const release = command(engine, moved, {type: 'move.end'});
        move.released = engine.validate(moved, release) === null;
        const stop = command(engine, moved, {type: 'move.stopUnits', units});
        move.stopped = engine.validate(moved, stop) === null;
        const finish = command(engine, moved, {type: 'endPhase'});
        move.finished = engine.validate(moved, finish) === null;
        const end = move.released ? checkedSubmit(engine, moved, release).state : moved;
        if (move.stopped) {
          const stopped = checkedSubmit(engine, moved, stop).state;
          assert(!stopped.ext['sk1.move']);
          for (const id of units) assert.equal(stopped.pieces[id].loc.hex, target);
        }
        if (move.finished) {
          const result = checkedSubmit(engine, moved, finish).state;
          assert.notEqual(result.phase, 'MPh');
          for (const p of Object.values(moved.pieces)) assert.deepEqual(result.pieces[p.id].loc, p.loc);
          if (key === 'ru.9.0.ru.628.4' && target === '1F3') {
            checkDecision(moved, 'd138');
            assert.equal(result.phase, 'DFPh');
            assert.deepEqual(Object.values(moved.pieces).map(p => p.side),
              [...Array(28).fill('ge'),...Array(25).fill('ru')]);
            assert(Object.values(moved.pieces).every(p => p.tags.slBerserk === undefined));
            const stack = Object.values(result.pieces).filter(p => p.loc.hex === target);
            assert.deepEqual(stack.map(p => p.defId).sort(), ['ru.628','ru.628','ru.628','ru.628','ru.L102']);
          }
        }
        if ((key === 'ru.9.0.ru.628.1,ru.9.0.ru.628.2' && target === '1F4') ||
            (origin === '1G3' && target === '1H2' && units.length === 3)) {
          checkGuards(engine, state, open, moved, units, origin, target);
        }
        for (const id of units) {
          assert.equal(state.pieces[id].loc.hex, origin);
          assert.equal(end.pieces[id].loc.hex, target);
          assert.deepEqual(end.ext['sl.tracks'][id], [target]);
        }
        move.ticks = moved.ext['sk1.move'].mfHere * 2;
        assert(Number.isSafeInteger(move.ticks));
      }
    }
  }
  assert.deepEqual(covered, offered);
  return moves;
}

// The archive exposes the live chart methods. The two column selectors
// are source imports, also exercised against the archived environment.
function charts(env) {
  const tables = env.statics.tables;
  const cells = tables.iftColumns.flatMap(column =>
    Array.from({length: 23}, (_, i) => {
      const score = i - 3;
      const {kind, n} = tables.ift(column, score);
      return {column, score, kind, n};
    }));
  const columns = Array.from({length: 321}, (_, i) => iftColumn(env, i / 8));
  const odds = [];
  for (let attack = 1; attack <= 36; attack++) {
    for (let defense = 1; defense <= 36; defense++) {
      const label = ccOdds(env, attack, defense);
      odds.push({attack, defense, label, kill: tables.ccKill(label)});
    }
  }
  return {cells, columns, odds};
}

function observe(make) {
  const { engine, current, destroyError, shots, links, quiet, victory, edgeFire } = opening(make);
  const hooks = {
    ...roadHooks,
    ...victoryHooks,
    ...combatHooks,
    'fire.los': [],
    'los.trace': ['sk1.los.terrain','sk1.los.smoke','sk1.los.hindrance-per-range','sk1.los.hindrance-blocks-at-6'],
    'smoke.losDrm': [],
    'fire.illegal': ['sk1.fire.legal.basic','sk1.fire.legal.action','sl.fire.heavyLoad',
      'sl.berserk.noPrepFire','sl.fire.returnedOnly'],
    'fire.fgLoc': [],
    'fire.targetLocations': [],
    'fire.targetsSeen': [],
    'fire.swLongRange': [],
    'fire.swPairFree': ['sl.mg.lmgPair'],
    'fire.partFp': ['sk1.fp.pbf','sk1.fp.long-range','sk1.fp.pinned','sk1.fp.advancing',
      'sk1.fp.subsequent','sk1.fp.smc-mg-area','sk1.fp.mg-long-area','sk1.fp.assault-fire'],
    'sw.destroyIllegal': ['sl.sw.destroy'],
    'phase.endBlocked': ['sk1.rout.end-blocked','sl.berserk.mustCharge'],
    'move.stopIllegal': [],
    'unit.actionIllegal': [],
    'hex.inPlay': [],
    'loc.adjacent': [],
    'stack.limit': [],
    'stack.cap': ['sl.stack.moving'],
    'hex.terrain': ['sk1.terrain.grain-season'],
    'move.stepCost': ['sk1.move.stepCost.base'],
    'move.cost': ['sk1.move.terrain-cost','sk1.move.smoke-cost','sl.move.road'],
    'move.cannotStart': ['sk1.move.can-start','sk1.queue.move','sl.move.plainOnly','sl.berserk.start'],
    'move.stepIllegal': ['sl.stack.step','sl.berserk.step'],
    'move.endIllegal': ['sl.stack.end','sl.berserk.keepGoing'],
  };
  for (const [query, expected] of Object.entries(hooks)) {
    const matches = t => t.query === query;
    assert.deepEqual(engine.ruleset.contributions.filter(matches).map(t => t.id), expected, query);
    const suppressed = engine.ruleset.suppressions.filter(s => expected.includes(s.target));
    const expectedSuppressed = query === 'fire.partFp'
      ? [['sk1.fp.subsequent',false],['sk1.fp.advancing',true]] : [];
    assert.deepEqual(suppressed.map(s => [s.target, !!s.when]), expectedSuppressed, query);
  }
  const before = JSON.stringify(current);
  const result = {
    shots, links, quiet, victory, edgeFire, alternate: otherOpening(make), charts: charts(engine.env(current)), destroyError,
    counters: counters(engine, current), combat: observeCombat(engine, current, command),
    roads: observeRoads(engine, current, command),
    moves: movement(engine, current), board: process.argv.includes("--board") ? observeBoard(engine, current) : null,
  };
  assert.equal(JSON.stringify(current), before, 'a branch changed the common opening');
  return result;
}

const sourceLogs = [];
const archiveLogs = [];
const source = observe(recordGames(newGame, sourceLogs));
const archived = observe(recordGames(create, archiveLogs));
assert.deepEqual(sourceLogs, archiveLogs, 'submitted commands or logged events differ');
const transitions = sourceLogs.flat();
const events = transitions.reduce((count, t) => count + t.events.length, 0);
assert.deepEqual(source, archived, 'source and selected archive differ');
assert.equal(sourceId, packageDigest(root), 'fork sources changed during comparison');
process.stdout.write(JSON.stringify({ currentId, sourceId, transitions: transitions.length, events, ...source }, (_, value) => value === undefined ? null : value) + '\n');
