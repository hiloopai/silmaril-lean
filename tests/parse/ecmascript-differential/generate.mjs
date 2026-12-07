// Seeded random programs for the differential check.
//
// The generator draws from the Silmaril ECMAScript slice plus nearby constructs
// outside it (templates, `?.`, `for`, reserved words as names, duplicate
// bindings), then mutates a third of the samples (deleting, inserting or
// swapping characters) so that many are invalid. It is deterministic in
// `seed`. Samples exercise the parser broadly; they are not an exhaustive
// enumeration and say nothing about inputs the generator cannot produce.

function rng(seed) {
  let state = seed >>> 0;
  return n => {
    state = (Math.imul(state, 1103515245) + 12345) & 0x7fffffff;
    return state % n;
  };
}

export function generate(seed, count, grammar = 1) {
  const rnd = rng(seed);
  const pick = a => a[rnd(a.length)];
  const names = ['a', 'b', 'c', 'x', 'y', 'f', 'async', 'of', 'get', 'eval', 'let', 'await', 'yield', 'default', '$', '_q'];
  const sp = () => pick([' ', ' ', ' ', '\n', '', '/*c*/', '\t', '//c\n', '/*\n*/']);

  function genE(d) {
    if (d <= 0) return pick([pick(names), '1', '0x1F', '.5', '1e3', '2n', "'s'", '"\\u{41}\\n"', 'this', 'null', 'true']);
    switch (rnd(grammar >= 2 ? 27 : 22)) {
      case 0: return genE(d - 1) + sp() + pick(['+', '-', '*', '/', '%', '**', '<<', '>>>', '<', '>=', '==', '!==', '&', '|', '^', 'in', 'instanceof']) + sp() + genE(d - 1);
      case 1: return genE(d - 1) + sp() + pick(['&&', '||', '??']) + sp() + genE(d - 1);
      case 2: return '(' + genE(d - 1) + ')';
      case 3: return pick(['-', '!', '~', 'typeof ', 'void ', 'delete ', '+', 'await ']) + genE(d - 1);
      case 4: return genE(d - 1) + sp() + '?' + sp() + genE(d - 1) + sp() + ':' + sp() + genE(d - 1);
      case 5: return pick(names) + sp() + pick(['=', '+=', '**=', '??=', '&&=']) + sp() + genE(d - 1);
      case 6: return genE(d - 1) + '.' + pick(names);
      case 7: return genE(d - 1) + '[' + genE(d - 1) + ']';
      case 8: return genE(d - 1) + '(' + (rnd(2) ? genE(d - 1) : '') + (rnd(3) ? '' : ',') + ')';
      case 9: return 'new ' + genE(d - 1) + (rnd(2) ? '()' : '');
      case 10: return 'import(' + genE(d - 1) + (rnd(3) ? '' : ', ' + genE(d - 1)) + ')';
      case 11: return '[' + genE(d - 1) + ', ' + genE(d - 1) + (rnd(2) ? ',' : '') + ']';
      case 12: return '{' + pick(['a: 1', 'a', '"b": 2', '3: x', 'default: y', '__proto__: 1, __proto__: 2']) + '}';
      case 13: return pick(['', 'async ']) + pick(['x', '(a, b)', '()', '(a,)', '(a, a)']) + sp() + '=>' + sp() + (rnd(2) ? genE(d - 1) : '{ return ' + genE(d - 1) + ' }');
      case 14: return pick(['', 'async ']) + 'function ' + pick(['', 'g']) + '(p) { ' + genS(d - 1) + ' }';
      case 15: return pick(['++', '--']) + genE(d - 1);
      case 16: return genE(d - 1) + sp() + pick(['++', '--']);
      case 17: return genE(d - 1) + ', ' + genE(d - 1);
      case 18: return 'import.meta';
      case 19: return '`t`';
      case 20: return genE(d - 1) + '?.x';
      // Grammar 2: optional chains and spread.
      case 22: return genE(d - 1) + sp() + pick(['?.', '?.[0]', '?.(', '?.b.c', '?.[x]?.(...y)', '?.(a)(b)']) + (rnd(2) ? '' : pick(['.d', '[e]', '()', '?.f']));
      case 23: return pick(['f', 'new F', 'g?.h', 'import']) + '(' + pick(['...a', '...a, b', 'a, ...b,', '...', '...a, ...' + genE(d - 1)]) + ')';
      case 24: return '[' + pick(['...a', '...a, b', 'a, ...b,', '...', '..., a']) + ']';
      case 25: return '({' + pick(['...a', '...a, b: 1', 'a, ...b,', '...', '...a.b?.c']) + '})';
      case 26: return pick(['new a?.b()', 'a?.b = 1', 'a?.b++', '(a?.b).c', 'delete a?.b', 'a?.b ?? c', 'a\n?.b']);
      default: return genE(d - 1);
    }
  }

  function genS(d) {
    if (d <= 0) return genE(0) + ';';
    switch (rnd(16)) {
      case 0: return pick(['var', 'let', 'const']) + ' ' + pick(names) + (rnd(3) ? ' = ' + genE(d - 1) : '') + (rnd(2) ? ', ' + pick(names) + ' = 1' : '') + pick([';', '', '\n']);
      case 1: return 'if (' + genE(d - 1) + ')' + sp() + genS(d - 1) + (rnd(2) ? sp() + 'else ' + genS(d - 1) : '');
      case 2: return 'while (' + genE(d - 1) + ') { ' + genS(d - 1) + ' ' + pick(['break;', 'continue', '']) + ' }';
      case 3: return '{ ' + genS(d - 1) + sp() + genS(d - 1) + ' }';
      case 4: return 'try { ' + genS(d - 1) + ' } ' + pick(['catch (e) { ' + genS(d - 1) + ' }', 'catch { }', 'finally { }', 'catch (e) { let e; }']);
      case 5: return 'throw' + pick([' ', '\n']) + genE(d - 1) + ';';
      case 6: return pick(['', 'async ']) + 'function ' + pick(names) + '(' + pick(['', 'a', 'a, b', 'a, a']) + ') { ' + genS(d - 1) + ' return' + sp() + genE(d - 1) + ' }';
      case 7: return 'return ' + genE(d - 1) + ';';
      case 8: return ';';
      case 9: return 'break;';
      case 10: return genE(d - 1) + sp() + genE(d - 1);
      case 11: return 'for (;;) {}';
      default: return genE(d) + pick([';', '\n', ' ', '']);
    }
  }

  function genM(d) {
    switch (rnd(9)) {
      case 0: return pick(['import x from "m";', 'import * as ns from "m"', 'import {a, b as c} from "m";', 'import "m";', 'import d, {e} from "m"', 'import {"s t" as u} from "m";', 'import {default} from "m";']);
      case 1: return pick(['export {a};', 'export {a as b, c as "d"};', 'export * from "m";', 'export * as z from "m";', 'export {x as default} from "m"', 'export {default} from "m";', 'export {default};']);
      case 2: return 'export ' + pick(['var', 'let', 'const']) + ' ' + pick(names) + ' = ' + genE(d) + ';';
      case 3: return 'export default ' + pick(['function () {}', 'async function f() { await 1 }', genE(d) + ';', 'async\nfunction g() {}']);
      case 4: return 'export function ' + pick(names) + '() {}';
      default: return genS(d);
    }
  }

  function mutate(s) {
    const k = rnd(4), i = rnd(s.length + 1);
    if (k === 0) return s.slice(0, i) + s.slice(i + 1 + rnd(3));
    if (k === 1) return s.slice(0, i) + pick([';', '\n', '(', ')', '{', '}', ',', '=', 'await ', 'let ', '?', '.', '=>']) + s.slice(i);
    if (k === 2) return s.slice(0, i) + s.slice(i, i + 2).split('').reverse().join('') + s.slice(i + 2);
    return s;
  }

  const samples = [];
  for (let i = 0; i < count; i++) {
    const goal = rnd(2) ? 'script' : 'module';
    let src = '';
    const k = 1 + rnd(3);
    for (let j = 0; j < k; j++) src += (goal === 'module' ? genM(1 + rnd(3)) : genS(1 + rnd(3))) + sp();
    const mutated = rnd(3) === 0;
    if (mutated) src = mutate(src);
    samples.push({ goal, src, mutated });
  }
  return samples;
}
