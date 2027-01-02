import assert from 'node:assert/strict';

// Only static geometry is compared here. Full submissions determine whether
// a line with a different result is used in a reachable fire declaration.
export function observeBoard(engine, state) {
  const env = engine.env(state);
  const map = env.statics.map;
  const cells = Array.from(map.hexes());
  const unit = 'ru.9.0.ru.628.1';
  assert.equal(state.pieces[unit].defId, 'ru.628');
  assert.equal(map.losMode, 'pixel');
  const trace = (from, to) => {
    const base = env.query('los.trace', {from,to}, {clear:true,hindrance:0,parts:[]});
    const result = env.query('fire.los', {from,decl:{target:to}}, base);
    assert.equal(result.hindrance, 0);
    if (!result.clear) assert.equal(result.blockedBy, 'terrain obstacle');
    return result.clear ? '.' : result.near ? '?' : '#';
  };
  return cells.map(({id:from,cube,terrain}) => {
    const neighbors = map.neighbors(from).map(to => {
      const viaRoad = map.roadHexside(from,to);
      const mf = env.query('move.cost', {unit,from,to,viaRoad}, 1);
      assert(Number.isSafeInteger(2 * mf));
      return {to,road:viaRoad,ticks:2 * mf};
    });
    const ranges = cells.map(h => map.distance(from,h.id));
    const sight = cells.map(h => trace(from,h.id)).join('');
    return {name:from, q:cube.q, r:cube.r, s:cube.s, terrain, neighbors, ranges, sight};
  });
}
