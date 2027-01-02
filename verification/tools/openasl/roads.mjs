import assert from 'node:assert/strict';
import { checkedSubmit } from './events.mjs';

export const roadHooks = {
  'move.roadBonusStep': [],
  'move.minimumMoveAllowed': [],
  'move.trailPoint': [],
};

// Record each decision before taking it. Neither route uses a leader,
// a carried weapon or a minimum-move exception.
export function observeRoads(engine, initial, command) {
  const {map, terrain} = engine.statics;
  const unit = 'ru.9.0.ru.628.10';
  assert.equal(initial.pieces[unit].loc.hex, '1E4');
  assert.equal(initial.pieces[unit].defId, 'ru.628');
  assert(!Object.values(initial.pieces).some(p => p.loc.by === unit));
  const neighbors = {
    '1E4': ['1E3','1F3','1F4','1E5','1D4','1D3'],
    '1D4': ['1D3','1E4','1E5','1D5','1C5','1C4'],
    '1C5': ['1C4','1D4','1D5','1C6','1B5','1B4'],
    '1B5': ['1B4','1C5','1C6','1B6','1A6','1A5'],
  };

  function route(target) {
    let state = initial;
    const steps = [];
    const play = action => {
      const current = engine.currentDecision(state);
      assert.equal(current.owner, 'ru');
      assert.equal(current.kind, 'phase');
      const cmd = command(engine,state,action);
      const offered = engine.legalActions(state,'ru',[action.type]).some(a =>
        a.type === action.type && (action.units ? a.units.join(',') === unit : a.to === action.to));
      const error = engine.validate(state,cmd);
      if (offered) assert.equal(error, null);
      if (error === null) {
        const accepted = checkedSubmit(engine, state,cmd);
        assert(!accepted.events.some(e => e.type === 'dice.rolled'));
        state = accepted.state;
      }
      return {id:current.id,offered,error};
    };
    const start = play({type:'move.start',units:[unit]});
    let previous = start;
    for (const to of ['1D4','1C5','1B5',target]) {
      if (previous.error !== null) break;
      const ms = state.ext['sk1.move'];
      const from = ms.hex;
      assert.deepEqual(state.hexMarkers, {});
      assert.deepEqual(ms.units,[unit]);
      assert.equal(ms.roadOnly, false);
      assert.equal(ms.assault, false);
      assert.equal(ms.allowance[unit], 4);
      assert.equal(ms.hexesEntered, steps.length);
      assert.equal(ms.spent[unit], (steps.at(-1)?.spent ?? 0) / 2);
      assert.equal(state.pieces[unit].loc.hex, from);
      assert.deepEqual(map.neighbors(from),neighbors[from]);
      assert.equal(map.offboardHex(to), undefined);
      assert.equal(map.hex(to).terrain, to === '1D4' ? 'building-wood' : 'open');
      assert.equal(terrain[map.hex(to).terrain].mf, to === '1D4' ? 2 : 1);
      assert.deepEqual(map.hex(to).features, to === '1D4' ? [] : ['road:paved']);
      for (const h of [from,to]) assert.equal(map.alias.get(h) ?? h, h);
      assert(!Object.values(state.pieces).some(p => p.loc.hex === to));
      const road = map.roadHexside(from,to);
      assert.equal(road,map.opts.roadHexsides.some(pair => pair.includes(from) && pair.includes(to)));
      previous = play({type:'move.step',to});
      const next = state.ext['sk1.move'];
      const spent = 2 * next.spent[unit];
      assert(Number.isSafeInteger(spent));
      if (previous.error === null) {
        assert.equal(next.hex, to);
        assert.equal(next.hexesEntered, steps.length + 1);
        assert.equal(next.viaRoad, road);
        assert.equal(state.pieces[unit].loc.hex, to);
        assert.equal(next.trail.at(-1).hex, to);
        assert.equal(2 * next.trail.at(-1).mp, spent - 2 * ms.spent[unit]);
      }
      steps.push({from,to,road,spent,...previous});
    }
    const release = previous.error === null ? play({type:'move.end'}) : null;
    const finish = release?.error === null ? play({type:'endPhase'}) : null;
    if (finish?.error === null) {
      assert.equal(state.phase,'DFPh');
      assert.equal(state.pieces[unit].loc.hex,target);
    }
    return {unit,target,start,steps,release,finish};
  }
  return ['1A5','1A6'].map(route);
}
