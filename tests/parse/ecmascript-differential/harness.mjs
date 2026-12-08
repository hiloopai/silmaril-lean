// Differential check of Silmaril.Parse.EcmaScript against acorn and Test262.
//
//   node harness.mjs selftest                     normalizer goldens (acorn side)
//   node harness.mjs prepare WORK TEST262_DIR     write WORK/corpus.bin, WORK/cases.json
//   node harness.mjs report WORK [--update]       read WORK/lean.out, write WORK/report.json,
//                                                 compare with expected-report.json
//
// run.sh drives the whole sequence. ACORN_DIR names the directory holding the
// pinned `node_modules/acorn`.

import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { acorn, oracle } from './oracle.mjs';
import { generate } from './generate.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const CONFIG = JSON.parse(fs.readFileSync(path.join(HERE, 'config.json'), 'utf8'));
const readJsonl = file => fs.readFileSync(path.join(HERE, file), 'utf8')
  .split('\n').filter(l => l.trim() && !l.startsWith('//')).map(l => JSON.parse(l));

// ---------- selftest: normalizer goldens ----------

function selftest() {
  const failures = [];
  for (const [goal, src, expected] of readJsonl('normalization.jsonl')) {
    const r = oracle(goal, src);
    const got = !r.accept ? 'reject' : r.outside !== undefined ? `outside:${r.outside}` : r.sexp;
    if (got !== expected) failures.push({ goal, src, expected, got });
  }
  return failures;
}

// ---------- test262 ----------

function frontmatter(text) {
  const m = text.match(/\/\*---([\s\S]*?)---\*\//);
  const yaml = m ? m[1] : '';
  const flags = (yaml.match(/^\s*flags:\s*\[([^\]]*)\]/m)?.[1] ?? '')
    .split(',').map(s => s.trim()).filter(Boolean);
  const neg = yaml.match(/^\s*negative:\s*\n((?:[ \t]+\S.*\n?)+)/m);
  let negative = null;
  if (neg) {
    negative = {
      phase: neg[1].match(/phase:\s*(\S+)/)?.[1],
      type: neg[1].match(/type:\s*(\S+)/)?.[1],
    };
  }
  return { flags, negative };
}

function walk(dir) {
  const out = [];
  for (const e of fs.readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name < b.name ? -1 : 1)) {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) out.push(...walk(p));
    else if (e.name.endsWith('.js')) out.push(p);
  }
  return out;
}

function test262Cases(root) {
  const cases = [];
  const skipped = { fixture: 0, noStrict: 0 };
  for (const dir of CONFIG.test262.directories) {
    for (const file of walk(path.join(root, dir))) {
      const id = path.relative(root, file);
      if (id.includes('_FIXTURE')) { skipped.fixture++; continue; }
      const text = fs.readFileSync(file, 'utf8');
      const { flags, negative } = frontmatter(text);
      // The Silmaril Script profile is strict; sloppy-only tests have no
      // expectation there.
      if (flags.includes('noStrict')) { skipped.noStrict++; continue; }
      cases.push({
        suite: 'test262', id, goal: flags.includes('module') ? 'module' : 'script', src: text,
        expect: negative && negative.phase === 'parse' ? 'reject' : 'accept',
      });
    }
  }
  return { cases, skipped };
}

// ---------- prepare ----------

function prepare(work, test262Root) {
  const cases = [];
  for (const [goal, src, expected] of readJsonl('normalization.jsonl')) {
    cases.push({ suite: 'normalization', id: `normalization:${cases.length}`, goal, src, expected });
  }
  for (const [goal, src] of readJsonl('curated.jsonl')) {
    cases.push({ suite: 'curated', id: `curated:${cases.filter(c => c.suite === 'curated').length + 1}`, goal, src });
  }
  const generated = {};
  for (const { seed, count, grammar } of CONFIG.generated) {
    const samples = generate(seed, count, grammar);
    generated[seed] = { count, grammar: grammar ?? 1, mutated: samples.filter(s => s.mutated).length };
    samples.forEach((s, i) => cases.push({ suite: `generated:${seed}`, id: `${seed}:${i}`, goal: s.goal, src: s.src }));
  }
  const t262 = test262Cases(test262Root);
  cases.push(...t262.cases);
  const bufs = [];
  for (const c of cases) {
    const bytes = Buffer.from(c.src, 'utf8');
    if (bytes.includes(0)) throw new Error(`NUL byte in case ${c.id}`);
    bufs.push(Buffer.from([c.goal === 'module' ? 0x6d : 0x73]), bytes, Buffer.from([0]));
  }
  fs.mkdirSync(work, { recursive: true });
  fs.writeFileSync(path.join(work, 'corpus.bin'), Buffer.concat(bufs));
  fs.writeFileSync(path.join(work, 'cases.json'),
    JSON.stringify({ generated, test262Skipped: t262.skipped, cases }));
}

// ---------- report ----------

const sha256 = s => crypto.createHash('sha256').update(s).digest('hex');
const inc = (o, k) => { o[k] = (o[k] ?? 0) + 1; };

function newSuite() {
  return {
    cases: 0, sha256: null,
    lean: { accept: 0, reject: 0 },
    acorn: { accept: 0, reject: 0, sloppyOnly: 0 },
    agree: { sameTree: 0, reject: 0 },
    failures: { leanAcceptsAcornRejects: [], treeMismatch: [], leanAcceptsOutsideNormalizer: [] },
    acornOnly: { outside: {}, inSlice: { byLeanError: {}, ids: [] } },
  };
}

function report(work, update) {
  const { generated, test262Skipped, cases } = JSON.parse(fs.readFileSync(path.join(work, 'cases.json'), 'utf8'));
  const lean = fs.readFileSync(path.join(work, 'lean.out'), 'utf8').split('\n');
  if (lean.length - 1 !== cases.length) throw new Error(`lean.out has ${lean.length - 1} lines for ${cases.length} cases`);
  const suites = {};
  const hashes = {};
  const normalization = { goldens: 0, acornSideFailures: [], leanSideFailures: [] };
  const t262 = {
    commit: CONFIG.test262.commit, directories: CONFIG.test262.directories, skipped: test262Skipped,
    negative: { total: 0, leanRejects: 0, leanAccepts: [], acornAccepts: [] },
    positive: { total: 0, leanAccepts: 0, acornRejects: [] },
    byDirectory: Object.fromEntries(CONFIG.test262.directories.map(d =>
      [d, { negative: 0, negativeLeanRejects: 0, positive: 0, positiveLeanAccepts: 0 }])),
  };
  cases.forEach((c, i) => {
    const s = (suites[c.suite] ??= newSuite());
    (hashes[c.suite] ??= crypto.createHash('sha256')).update(c.goal + '\0' + c.src + '\0');
    s.cases++;
    const line = lean[i];
    const leanOk = line.startsWith('OK ');
    const leanSexp = leanOk ? line.slice(3) : null;
    leanOk ? s.lean.accept++ : s.lean.reject++;
    const r = oracle(c.goal, c.src);
    r.accept ? s.acorn.accept++ : s.acorn.reject++;
    if (r.sloppyOnly) s.acorn.sloppyOnly++;

    if (leanOk && !r.accept) s.failures.leanAcceptsAcornRejects.push(c.id);
    else if (leanOk && r.outside !== undefined) s.failures.leanAcceptsOutsideNormalizer.push(`${c.id} (${r.outside})`);
    else if (leanOk) {
      if (leanSexp === r.sexp) s.agree.sameTree++;
      else s.failures.treeMismatch.push(c.id);
    } else if (r.accept) {
      if (r.outside !== undefined) inc(s.acornOnly.outside, r.outside);
      else {
        // Grouped by Silmaril's error message (positions dropped), so profile
        // choices such as `await` as a Script identifier are counted by kind.
        inc(s.acornOnly.inSlice.byLeanError, line.replace(/^ERR \d+ /, ''));
        if (!c.suite.startsWith('generated:')) s.acornOnly.inSlice.ids.push(c.id);
      }
    } else s.agree.reject++;

    if (c.suite === 'normalization') {
      normalization.goldens++;
      const got = !r.accept ? 'reject' : r.outside !== undefined ? `outside:${r.outside}` : r.sexp;
      if (got !== c.expected) normalization.acornSideFailures.push(c.id);
      const leanExpected = c.expected.startsWith('(') ? `OK ${c.expected}` : null;
      if (leanExpected ? line !== leanExpected : leanOk) normalization.leanSideFailures.push(c.id);
    }
    if (c.suite === 'test262') {
      const dir = t262.byDirectory[CONFIG.test262.directories.find(d => c.id.startsWith(d + '/'))];
      if (c.expect === 'reject') { dir.negative++; if (!leanOk) dir.negativeLeanRejects++; }
      else { dir.positive++; if (leanOk) dir.positiveLeanAccepts++; }
      if (c.expect === 'reject') {
        t262.negative.total++;
        if (leanOk) t262.negative.leanAccepts.push(c.id); else t262.negative.leanRejects++;
        if (r.accept) t262.negative.acornAccepts.push(c.id);
      } else {
        t262.positive.total++;
        if (leanOk) t262.positive.leanAccepts++;
        if (!r.accept && !r.sloppyOnly) t262.positive.acornRejects.push(c.id);
      }
    }
  });
  for (const [k, h] of Object.entries(hashes)) suites[k].sha256 = h.digest('hex');
  for (const s of Object.values(suites)) {
    s.acornOnly.outside = Object.fromEntries(Object.entries(s.acornOnly.outside).sort());
    s.acornOnly.inSlice.byLeanError = Object.fromEntries(Object.entries(s.acornOnly.inSlice.byLeanError).sort());
  }

  const failed =
    normalization.acornSideFailures.length + normalization.leanSideFailures.length +
    t262.negative.leanAccepts.length +
    Object.values(suites).reduce((n, s) => n + s.failures.leanAcceptsAcornRejects.length +
      s.failures.treeMismatch.length + s.failures.leanAcceptsOutsideNormalizer.length, 0);

  const result = {
    oracle: { name: 'acorn', version: acorn.version, ecmaVersion: CONFIG.oracle.ecmaVersion },
    generated: Object.fromEntries(CONFIG.generated.map(({ seed }) => [seed, generated[seed]])),
    normalization, test262: t262, suites,
    totals: {
      cases: cases.length,
      bothAcceptSameTree: Object.values(suites).reduce((n, s) => n + s.agree.sameTree, 0),
      failures: failed,
    },
  };
  const environment = {
    node: process.version,
    corpusSha256: sha256(fs.readFileSync(path.join(work, 'corpus.bin'))),
    leanToolchain: fs.readFileSync(path.join(HERE, '../../../lean-toolchain'), 'utf8').trim(),
  };
  fs.writeFileSync(path.join(work, 'report.json'), JSON.stringify({ environment, ...result }, null, 1) + '\n');

  const expectedPath = path.join(HERE, 'expected-report.json');
  const text = JSON.stringify(result, null, 1) + '\n';
  console.log(JSON.stringify(result.totals));
  if (failed) console.error(`FAIL: ${failed} differential failures; see ${path.join(work, 'report.json')}`);
  if (update) {
    fs.writeFileSync(expectedPath, text);
    console.log(`updated ${expectedPath}`);
  } else if (!fs.existsSync(expectedPath) || fs.readFileSync(expectedPath, 'utf8') !== text) {
    console.error(`FAIL: report differs from expected-report.json (rerun with --update after review)`);
    return 1;
  }
  return failed ? 1 : 0;
}

const [cmd, ...args] = process.argv.slice(2);
if (cmd === 'selftest') {
  const f = selftest();
  for (const x of f) console.error(JSON.stringify(x));
  console.log(`normalization goldens: ${f.length} failures`);
  process.exit(f.length ? 1 : 0);
} else if (cmd === 'prepare') {
  prepare(args[0], args[1]);
} else if (cmd === 'report') {
  process.exit(report(args[0], args.includes('--update')));
} else {
  console.error('usage: harness.mjs selftest | prepare WORK TEST262_DIR | report WORK [--update]');
  process.exit(2);
}
