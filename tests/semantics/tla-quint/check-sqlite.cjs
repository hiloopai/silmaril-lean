// Compare TLC's state graphs for the SqliteFileCommit exports with
// SqliteFileCommit.json, whose lists the Lean regression derives from FileStep.
const assert = require('node:assert/strict');
const { readFileSync } = require('node:fs');
const { join } = require('node:path');

const oracle = require('./SqliteFileCommit.json');
const work = process.argv[2];
const key = value => JSON.stringify(value);
const sorted = values => values.map(key).sort();

// Labels hold `done = TRUE|FALSE` and the two integer coordinates.
function readTlcGraph(file) {
  const dot = readFileSync(join(work, file), 'utf8');
  const nodes = new Map();
  const initial = [];
  for (const [, id, label, attributes] of dot.matchAll(/^(-?\d+) \[label="([^"]*)"(.*)$/gm)) {
    const fields = new Map([...label.matchAll(/(\w+) = (TRUE|FALSE|-?\d+)/g)]
      .map(([, name, value]) => [name, value === 'TRUE' ? true : value === 'FALSE' ? false : Number(value)]));
    assert.deepEqual([...fields.keys()].sort(), [...oracle.variables].sort(), file + ': state fields');
    const state = oracle.variables.map(name => fields.get(name));
    nodes.set(id, state);
    if (attributes.includes('style = filled')) initial.push(state);
  }
  const transitions = [];
  for (const [, from, to] of dot.matchAll(/^(-?\d+) -> (-?\d+) \[/gm)) {
    assert.ok(nodes.has(from) && nodes.has(to), file + ': missing TLC node');
    transitions.push([nodes.get(from), nodes.get(to)]);
  }
  return { states: [...nodes.values()], initial, transitions };
}

// Every represented state as an initial state: the complete raw relation.
const all = readTlcGraph('SqliteRepresented.dot');
assert.deepEqual(sorted(all.states), sorted(oracle.states), 'represented states');
assert.deepEqual(sorted(all.initial), sorted(oracle.states), 'represented initial states');
assert.deepEqual(sorted(all.transitions), sorted(oracle.transitions), 'complete q_step relation');

// From q_init: the reachable part of the same relation.
const reachable = new Set(oracle.initial.map(key));
for (let grown = true; grown;) {
  grown = false;
  for (const [from, to] of oracle.transitions) {
    if (reachable.has(key(from)) && !reachable.has(key(to))) {
      reachable.add(key(to));
      grown = true;
    }
  }
}
const reach = readTlcGraph('SqliteFileCommit.dot');
assert.deepEqual(sorted(reach.states), [...reachable].sort(), 'reachable states');
assert.deepEqual(sorted(reach.initial), sorted(oracle.initial), 'initial states');
assert.deepEqual(sorted(reach.transitions),
  sorted(oracle.transitions.filter(([from]) => reachable.has(key(from)))), 'reachable steps');

// The negative control reaches a torn database with no journal.
const early = readTlcGraph('SqliteEarlyWrite.dot');
assert.ok(early.states.some(state => key(state) === key([false, 1, 0])),
  'SqliteEarlyWrite: torn database without a journal is reachable');
console.log(`SqliteFileCommit: TLC agrees on ${all.transitions.length} transitions over ` +
  `${all.states.length} represented states and ${reach.states.length} reachable states; ` +
  `SqliteEarlyWrite reaches a torn database without a journal`);
