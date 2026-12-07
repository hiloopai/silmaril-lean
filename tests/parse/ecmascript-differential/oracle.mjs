// The pinned oracle: acorn, plus the strict normalizer.
//
// ACORN_DIR names the directory holding the pinned `node_modules/acorn`
// (run.sh installs it from package-lock.json).

import fs from 'node:fs';
import path from 'node:path';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';
import { program as normalize, Outside } from './normalize.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const CONFIG = JSON.parse(fs.readFileSync(path.join(HERE, 'config.json'), 'utf8'));
const acornDir = process.env.ACORN_DIR;
if (!acornDir) throw new Error('ACORN_DIR is not set (run.sh sets it)');
export const acorn = createRequire(path.resolve(acornDir, 'package.json'))('acorn');
if (acorn.version !== CONFIG.oracle.version) {
  throw new Error(`acorn ${acorn.version} is not the pinned ${CONFIG.oracle.version}`);
}

/** acorn's verdict. A Script must parse both as sloppy and as strict code
 * (the Silmaril profile); the tree is the sloppy parse. */
export function oracle(goal, src) {
  const opts = {
    ecmaVersion: CONFIG.oracle.ecmaVersion,
    sourceType: goal,
    allowHashBang: true,
  };
  let ast;
  try { ast = acorn.parse(src, opts); } catch { return { accept: false }; }
  if (goal === 'script') {
    const strict = src.startsWith('#!')
      ? src.replace(/^#![^\n\r\u2028\u2029]*/, m => m + '\n"use strict";')
      : '"use strict";' + src;
    try { acorn.parse(strict, opts); } catch { return { accept: false, sloppyOnly: true }; }
  }
  try { return { accept: true, sexp: normalize(ast) }; } catch (e) {
    if (e instanceof Outside) return { accept: true, outside: e.reason };
    throw e;
  }
}
