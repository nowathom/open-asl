import assert from 'node:assert/strict';

const journals = new WeakMap();

// Only these fresh, offline fixtures are instrumented. Keep the two event
// streams in memory for comparison and return only the counts to Lean.
export function recordGames(make, games) {
  return (...args) => {
    const game = make(...args);
    const log = [];
    assert(!journals.has(game.engine));
    journals.set(game.engine, log);
    games.push(log);
    return game;
  };
}

export function checkedSubmit(engine, state, command) {
  const prior = JSON.stringify(state);
  try {
    const result = engine.submit(state, command);
    let seq = state.seq;
    for (const event of result.events) assert.equal(event.seq, ++seq);
    assert.equal(result.state.seq, seq);
    assert.deepEqual(engine.applyEvents(state, result.events), result.state);
    journals.get(engine).push({command, seq:state.seq, events:result.events});
    return result;
  } finally {
    assert.equal(JSON.stringify(state), prior, 'submission or replay mutated the input');
  }
}
