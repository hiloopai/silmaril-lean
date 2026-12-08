// Strict ESTree -> canonical S-expression normalizer.
//
// Prints acorn's ESTree output in the format of `Silmaril.Parse.EcmaScript.Sexp`.
// It is strict: every node type it accepts has a fixed set of fields, and each
// field is either encoded or checked to hold the value the Silmaril slice
// implies (for example `computed: false`, `generator: false`). Any other node,
// field or value throws `Outside`, so a construct outside the slice can never be
// silently dropped and then compared equal. `normalization.jsonl` pins expected
// outputs; `harness.mjs selftest` checks them against both normalizers.

export class Outside extends Error {
  constructor(reason) { super(reason); this.reason = reason; }
}

const out = reason => { throw new Outside(reason); };

// Fields every node may carry that carry no syntax.
const POSITION = new Set(['type', 'start', 'end']);

function shape(node, fields, checks = {}) {
  for (const k of Object.keys(node)) {
    if (!POSITION.has(k) && !fields.includes(k) && !(k in checks)) out(`${node.type}.${k}`);
  }
  for (const [k, v] of Object.entries(checks)) {
    // A field that is absent is treated as having its default.
    if (k in node && node[k] !== v) out(`${node.type}.${k}=${JSON.stringify(node[k])}`);
  }
}

const codePoints = s => {
  const cps = [];
  for (let i = 0; i < s.length; i++) {
    const c = s.codePointAt(i);
    if (c >= 0xd800 && c <= 0xdfff) out('lone-surrogate');
    if (c > 0xffff) i++;
    cps.push(c);
  }
  return '(' + cps.join(' ') + ')';
};
const name = n => {
  if (!/^[A-Za-z$_][A-Za-z0-9$_]*$/.test(n)) out('non-ascii-identifier');
  return `"${n}"`;
};
const optional = (f, x) => (x == null ? '_' : f(x));

function identifier(node) {
  if (node.type !== 'Identifier') out(`pattern:${node.type}`);
  shape(node, ['name']);
  return name(node.name);
}

function literal(e) {
  shape(e, ['value', 'raw', 'bigint']);
  if (e.raw === 'null') return '(null)';
  if (typeof e.value === 'boolean') return `(bool ${e.value})`;
  if (typeof e.value === 'string') return `(str ${codePoints(e.value)})`;
  if (typeof e.value === 'number' || 'bigint' in e) return `(num ${e.raw})`;
  return out('literal');
}

function key(p) {
  const k = p.key;
  if (k.type === 'Identifier') return `(k ${identifier(k)})`;
  if (k.type !== 'Literal') out(`key:${k.type}`);
  shape(k, ['value', 'raw', 'bigint']);
  if (typeof k.value === 'string') return `(ks ${codePoints(k.value)})`;
  if (typeof k.value === 'number' || 'bigint' in k) return `(kn ${k.raw})`;
  return out('key-literal');
}

function args(list) {
  return list.map(x => {
    if (x === null) out('hole');
    if (x.type === 'SpreadElement') { shape(x, ['argument']); return ` (spread ${expr(x.argument)})`; }
    return ' ' + expr(x);
  }).join('');
}

export function expr(e) {
  switch (e.type) {
    case 'ThisExpression': shape(e, []); return '(this)';
    case 'Identifier': return `(id ${identifier(e)})`;
    case 'Literal': return literal(e);
    case 'ArrayExpression': shape(e, ['elements']); return '(array' + args(e.elements) + ')';
    case 'ObjectExpression':
      shape(e, ['properties']);
      return '(object' + e.properties.map(p => {
        if (p.type === 'SpreadElement') { shape(p, ['argument']); return ` (spread ${expr(p.argument)})`; }
        if (p.type !== 'Property') out(`property:${p.type}`);
        shape(p, ['key', 'value', 'shorthand'], { kind: 'init', method: false, computed: false });
        if (p.shorthand) {
          if (p.value.type !== 'Identifier') out('shorthand-pattern');
          return ` (short ${identifier(p.key)})`;
        }
        return ` (init ${key(p)} ${expr(p.value)})`;
      }).join('') + ')';
    case 'FunctionExpression': return fn(e);
    case 'ArrowFunctionExpression':
      shape(e, ['async', 'params', 'body', 'expression'], { id: null, generator: false });
      return `(arrow ${e.async} (${e.params.map(identifier).join(' ')}) ` +
        (e.expression ? `(expr ${expr(e.body)})` : '(block' + body(block(e.body)) + ')') + ')';
    case 'MemberExpression': {
      shape(e, ['object', 'property', 'computed', 'optional']);
      if (e.object.type === 'Super') out('super');
      if (e.property.type === 'PrivateIdentifier') out('private-name');
      const q = e.optional ? '?' : '';
      return e.computed ? `(index${q} ${expr(e.object)} ${expr(e.property)})`
        : `(member${q} ${expr(e.object)} ${identifier(e.property)})`;
    }
    case 'CallExpression':
      shape(e, ['callee', 'arguments', 'optional']);
      if (e.callee.type === 'Super') out('super');
      return `(call${e.optional ? '?' : ''} ${expr(e.callee)}` + args(e.arguments) + ')';
    case 'ChainExpression': shape(e, ['expression']); return `(chain ${expr(e.expression)})`;
    case 'NewExpression':
      shape(e, ['callee', 'arguments']);
      return `(new ${expr(e.callee)}` + args(e.arguments) + ')';
    case 'ImportExpression':
      shape(e, ['source', 'options'], { phase: null });
      return `(import ${expr(e.source)} ${optional(expr, e.options)})`;
    case 'MetaProperty':
      shape(e, ['meta', 'property']);
      if (e.meta.name !== 'import' || e.property.name !== 'meta') out('new.target');
      return '(importmeta)';
    case 'UnaryExpression':
      shape(e, ['operator', 'argument'], { prefix: true });
      return `(unary ${e.operator} ${expr(e.argument)})`;
    case 'UpdateExpression':
      shape(e, ['operator', 'prefix', 'argument']);
      return `(update ${e.operator} ${e.prefix} ${expr(e.argument)})`;
    case 'BinaryExpression':
      shape(e, ['operator', 'left', 'right']);
      if (e.left.type === 'PrivateIdentifier') out('private-in');
      return `(binary ${e.operator} ${expr(e.left)} ${expr(e.right)})`;
    case 'LogicalExpression':
      shape(e, ['operator', 'left', 'right']);
      return `(logical ${e.operator} ${expr(e.left)} ${expr(e.right)})`;
    case 'ConditionalExpression':
      shape(e, ['test', 'consequent', 'alternate']);
      return `(cond ${expr(e.test)} ${expr(e.consequent)} ${expr(e.alternate)})`;
    case 'AssignmentExpression':
      shape(e, ['operator', 'left', 'right']);
      if (e.left.type === 'ObjectPattern' || e.left.type === 'ArrayPattern') out('destructuring');
      return `(assign ${e.operator} ${expr(e.left)} ${expr(e.right)})`;
    case 'AwaitExpression': shape(e, ['argument']); return `(await ${expr(e.argument)})`;
    case 'SequenceExpression':
      shape(e, ['expressions']);
      return e.expressions.slice(1).reduce((a, x) => `(seq ${a} ${expr(x)})`, expr(e.expressions[0]));
    default: return out(`expr:${e.type}`);
  }
}

function block(b) {
  if (b.type !== 'BlockStatement') out(`block:${b.type}`);
  shape(b, ['body']);
  return b.body;
}

function fn(f) {
  shape(f, ['id', 'async', 'params', 'body'], { generator: false, expression: false });
  return `(fn ${optional(identifier, f.id)} ${f.async} (${f.params.map(identifier).join(' ')})` +
    body(block(f.body)) + ')';
}

const body = ss => ss.map(s => ' ' + stmt(s)).join('');

export function stmt(s) {
  switch (s.type) {
    case 'VariableDeclaration':
      shape(s, ['kind', 'declarations']);
      if (!['var', 'let', 'const'].includes(s.kind)) out(`declaration:${s.kind}`);
      return `(decl ${s.kind}` + s.declarations.map(d => {
        shape(d, ['id', 'init']);
        return ` (${identifier(d.id)} ${optional(expr, d.init)})`;
      }).join('') + ')';
    case 'FunctionDeclaration': return fn(s);
    case 'ExpressionStatement':
      // `directive` holds the raw text of a directive-prologue string; the tree
      // is the same expression statement.
      shape(s, ['expression', 'directive']);
      return `(expr ${expr(s.expression)})`;
    case 'BlockStatement': return '(block' + body(block(s)) + ')';
    case 'EmptyStatement': shape(s, []); return '(empty)';
    case 'IfStatement':
      shape(s, ['test', 'consequent', 'alternate']);
      return `(if ${expr(s.test)} ${stmt(s.consequent)} ${optional(stmt, s.alternate)})`;
    case 'WhileStatement':
      shape(s, ['test', 'body']);
      return `(while ${expr(s.test)} ${stmt(s.body)})`;
    case 'BreakStatement': shape(s, [], { label: null }); return '(break)';
    case 'ContinueStatement': shape(s, [], { label: null }); return '(continue)';
    case 'ReturnStatement': shape(s, ['argument']); return `(return ${optional(expr, s.argument)})`;
    case 'ThrowStatement': shape(s, ['argument']); return `(throw ${expr(s.argument)})`;
    case 'TryStatement':
      shape(s, ['block', 'handler', 'finalizer']);
      return '(try (block' + body(block(s.block)) + ') ' +
        optional(h => {
          shape(h, ['param', 'body']);
          return `(catch ${optional(identifier, h.param)} (block` + body(block(h.body)) + '))';
        }, s.handler) + ' ' +
        optional(f => '(block' + body(block(f)) + ')', s.finalizer) + ')';
    default: return out(`stmt:${s.type}`);
  }
}

const moduleExportName = n => {
  if (n.type === 'Identifier') { shape(n, ['name']); return `"${n.name}"`; }
  if (n.type !== 'Literal' || typeof n.value !== 'string') out('module-export-name');
  shape(n, ['value', 'raw']);
  return `(s ${codePoints(n.value)})`;
};

function source(src) {
  shape(src, ['value', 'raw']);
  return codePoints(src.value);
}

function moduleItem(s) {
  switch (s.type) {
    case 'ImportDeclaration':
      shape(s, ['specifiers', 'source', 'attributes'], { phase: null });
      if (s.attributes && s.attributes.length) out('import-attributes');
      return `(importdecl ${source(s.source)}` + s.specifiers.map(p => {
        if (p.type === 'ImportDefaultSpecifier') { shape(p, ['local']); return ` (default ${identifier(p.local)})`; }
        if (p.type === 'ImportNamespaceSpecifier') { shape(p, ['local']); return ` (ns ${identifier(p.local)})`; }
        shape(p, ['imported', 'local']);
        return ` (spec ${moduleExportName(p.imported)} ${identifier(p.local)})`;
      }).join('') + ')';
    case 'ExportNamedDeclaration':
      shape(s, ['declaration', 'specifiers', 'source', 'attributes']);
      if (s.attributes && s.attributes.length) out('import-attributes');
      if (s.declaration) return `(export ${stmt(s.declaration)})`;
      return '(exportnamed ' + optional(source, s.source) + s.specifiers.map(p => {
        shape(p, ['local', 'exported']);
        return ` (spec ${moduleExportName(p.local)} ${moduleExportName(p.exported)})`;
      }).join('') + ')';
    case 'ExportDefaultDeclaration':
      shape(s, ['declaration']);
      if (s.declaration.type === 'FunctionDeclaration') return `(exportdefault ${fn(s.declaration)})`;
      if (s.declaration.type === 'ClassDeclaration') out('class');
      return `(exportdefault ${expr(s.declaration)})`;
    case 'ExportAllDeclaration':
      shape(s, ['exported', 'source', 'attributes']);
      if (s.attributes && s.attributes.length) out('import-attributes');
      return `(exportall ${optional(moduleExportName, s.exported)} ${source(s.source)})`;
    default: return stmt(s);
  }
}

/** The canonical S-expression of an acorn `Program` node. */
export function program(ast) {
  shape(ast, ['body', 'sourceType']);
  return ast.sourceType === 'module'
    ? '(module' + ast.body.map(x => ' ' + moduleItem(x)).join('') + ')'
    : '(script' + body(ast.body) + ')';
}
