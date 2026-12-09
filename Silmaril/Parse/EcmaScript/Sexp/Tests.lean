module

import Silmaril.Parse.EcmaScript.Defs
import Silmaril.Parse.EcmaScript.Sexp.Defs
meta import Silmaril.Parse.EcmaScript.Defs
meta import Silmaril.Parse.EcmaScript.Sexp.Defs

/-!
# The canonical S-expressions of the normalizer goldens

Every in-slice golden of `tests/parse/ecmascript-differential/normalization.jsonl`,
checked here on the Lean side in every build. The opt-in differential harness
checks the same file against the ESTree normalizer and acorn.
-/

namespace Silmaril.Parse.EcmaScript.Sexp.Tests

open Silmaril.Parse.EcmaScript

def sexp (goal : Goal) (src : String) : Option String :=
  (parse? goal src.toUTF8.data.toList).map Sexp.program

#guard sexp .script "this; x; null; true; false; 0x1Fn; 1.5e-3; 'a\\u{1F600}\\n';" ==
  some "(script (expr (this)) (expr (id \"x\")) (expr (null)) (expr (bool true)) (expr (bool false)) (expr (num 0x1Fn)) (expr (num 1.5e-3)) (expr (str (97 128512 10))))"

#guard sexp .script "[a, b,]; ({a, 'b': 1, 2: c, default: d});" ==
  some "(script (expr (array (id \"a\") (id \"b\"))) (expr (object (short \"a\") (init (ks (98)) (num 1)) (init (kn 2) (id \"c\")) (init (k \"default\") (id \"d\")))))"

#guard sexp .script "x = function f(a, b) { return a }; y = async function () { await 1 };" ==
  some "(script (expr (assign = (id \"x\") (fn \"f\" false (\"a\" \"b\") (return (id \"a\"))))) (expr (assign = (id \"y\") (fn _ true () (expr (await (num 1)))))))"

#guard sexp .script "f = (a) => a; g = async (a, b) => { return b }; h = async => async;" ==
  some "(script (expr (assign = (id \"f\") (arrow false (\"a\") (expr (id \"a\"))))) (expr (assign = (id \"g\") (arrow true (\"a\" \"b\") (block (return (id \"b\")))))) (expr (assign = (id \"h\") (arrow false (\"async\") (expr (id \"async\"))))))"

#guard sexp .script "a.b[c](d, e).f; new X; new X(1)(2); new new X()();" ==
  some "(script (expr (member (call (index (member (id \"a\") \"b\") (id \"c\")) (id \"d\") (id \"e\")) \"f\")) (expr (new (id \"X\"))) (expr (call (new (id \"X\") (num 1)) (num 2))) (expr (new (new (id \"X\")))))"

#guard sexp .script "import('m'); import('m', {with: {type: 'json'}});" ==
  some "(script (expr (import (str (109)) _)) (expr (import (str (109)) (object (init (k \"with\") (object (init (k \"type\") (str (106 115 111 110)))))))))"

#guard sexp .module "import.meta.url" ==
  some "(module (expr (member (importmeta) \"url\")))"

#guard sexp .script "-a; +a; !a; ~a; typeof a; void a; delete a.b; ++a; a--;" ==
  some "(script (expr (unary - (id \"a\"))) (expr (unary + (id \"a\"))) (expr (unary ! (id \"a\"))) (expr (unary ~ (id \"a\"))) (expr (unary typeof (id \"a\"))) (expr (unary void (id \"a\"))) (expr (unary delete (member (id \"a\") \"b\"))) (expr (update ++ true (id \"a\"))) (expr (update -- false (id \"a\"))))"

#guard sexp .script "a ** b * c / d % e + f - g << h >> i >>> j < k > l <= m >= n instanceof o in p == q != r === s !== t & u ^ v | w;" ==
  some "(script (expr (binary | (binary ^ (binary & (binary !== (binary === (binary != (binary == (binary in (binary instanceof (binary >= (binary <= (binary > (binary < (binary >>> (binary >> (binary << (binary - (binary + (binary % (binary / (binary * (binary ** (id \"a\") (id \"b\")) (id \"c\")) (id \"d\")) (id \"e\")) (id \"f\")) (id \"g\")) (id \"h\")) (id \"i\")) (id \"j\")) (id \"k\")) (id \"l\")) (id \"m\")) (id \"n\")) (id \"o\")) (id \"p\")) (id \"q\")) (id \"r\")) (id \"s\")) (id \"t\")) (id \"u\")) (id \"v\")) (id \"w\"))))"

#guard sexp .script "a && b || c; a ?? b; a ? b : c;" ==
  some "(script (expr (logical || (logical && (id \"a\") (id \"b\")) (id \"c\"))) (expr (logical ?? (id \"a\") (id \"b\"))) (expr (cond (id \"a\") (id \"b\") (id \"c\"))))"

#guard sexp .script "a = 1; a *= 1; a /= 1; a %= 1; a += 1; a -= 1; a <<= 1; a >>= 1; a >>>= 1; a &= 1; a ^= 1; a |= 1; a **= 1; a &&= 1; a ||= 1; a ??= 1;" ==
  some "(script (expr (assign = (id \"a\") (num 1))) (expr (assign *= (id \"a\") (num 1))) (expr (assign /= (id \"a\") (num 1))) (expr (assign %= (id \"a\") (num 1))) (expr (assign += (id \"a\") (num 1))) (expr (assign -= (id \"a\") (num 1))) (expr (assign <<= (id \"a\") (num 1))) (expr (assign >>= (id \"a\") (num 1))) (expr (assign >>>= (id \"a\") (num 1))) (expr (assign &= (id \"a\") (num 1))) (expr (assign ^= (id \"a\") (num 1))) (expr (assign |= (id \"a\") (num 1))) (expr (assign **= (id \"a\") (num 1))) (expr (assign &&= (id \"a\") (num 1))) (expr (assign ||= (id \"a\") (num 1))) (expr (assign ??= (id \"a\") (num 1))))"

#guard sexp .script "a, b, c;" ==
  some "(script (expr (seq (seq (id \"a\") (id \"b\")) (id \"c\"))))"

#guard sexp .script "var a = 1, b; let c; const d = 2; function e() {} async function g() {}" ==
  some "(script (decl var (\"a\" (num 1)) (\"b\" _)) (decl let (\"c\" _)) (decl const (\"d\" (num 2))) (fn \"e\" false ()) (fn \"g\" true ()))"

#guard sexp .script "{ ; } if (a) b; else c; if (a) b; while (a) { break; continue }" ==
  some "(script (block (empty)) (if (id \"a\") (expr (id \"b\")) (expr (id \"c\"))) (if (id \"a\") (expr (id \"b\")) _) (while (id \"a\") (block (break) (continue))))"

#guard sexp .script "function f() { return; } function g() { return 1 } throw x;" ==
  some "(script (fn \"f\" false () (return _)) (fn \"g\" false () (return (num 1))) (throw (id \"x\")))"

#guard sexp .script "try {} catch (e) {} try {} catch {} finally { x } try {} finally {}" ==
  some "(script (try (block) (catch \"e\" (block)) _) (try (block) (catch _ (block)) (block (expr (id \"x\")))) (try (block) _ (block)))"

#guard sexp .script "'use strict'; x" ==
  some "(script (expr (str (117 115 101 32 115 116 114 105 99 116))) (expr (id \"x\")))"

#guard sexp .module "import a from 'm'; import * as b from 'm'; import {c, d as e, 'f g' as h} from 'm'; import 'n'; import {} from 'o'; import i, {j} from 'p';" ==
  some "(module (importdecl (109) (default \"a\")) (importdecl (109) (ns \"b\")) (importdecl (109) (spec \"c\" \"c\") (spec \"d\" \"e\") (spec (s (102 32 103)) \"h\")) (importdecl (110)) (importdecl (111)) (importdecl (112) (default \"i\") (spec \"j\" \"j\")))"

#guard sexp .module "export var a = 1; export let b; export const c = 2; export function d() {} export async function e() {}" ==
  some "(module (export (decl var (\"a\" (num 1)))) (export (decl let (\"b\" _))) (export (decl const (\"c\" (num 2)))) (export (fn \"d\" false ())) (export (fn \"e\" true ())))"

#guard sexp .module "export default function () {}" ==
  some "(module (exportdefault (fn _ false ())))"

#guard sexp .module "export default function f() {}" ==
  some "(module (exportdefault (fn \"f\" false ())))"

#guard sexp .module "export default 1 + 2;" ==
  some "(module (exportdefault (binary + (num 1) (num 2))))"

#guard sexp .module "export {a, a as b, a as 'c d'}; export {x as y} from 'm'; export {'s' as default} from 'm'; export * from 'm'; export * as n from 'm'; export * as 'o p' from 'm'; var a;" ==
  some "(module (exportnamed _ (spec \"a\" \"a\") (spec \"a\" \"b\") (spec \"a\" (s (99 32 100)))) (exportnamed (109) (spec \"x\" \"y\")) (exportnamed (109) (spec (s (115)) \"default\")) (exportall _ (109)) (exportall \"n\" (109)) (exportall (s (111 32 112)) (109)) (decl var (\"a\" _)))"

#guard sexp .script "#!/usr/bin/env node\nx" ==
  some "(script (expr (id \"x\")))"

#guard sexp .script "function f() { 'use strict'; return this }" ==
  some "(script (fn \"f\" false () (expr (str (117 115 101 32 115 116 114 105 99 116))) (return (this))))"

#guard sexp .script "a?.b" ==
  some "(script (expr (chain (member? (id \"a\") \"b\"))))"

#guard sexp .script "f(...a)" ==
  some "(script (expr (call (id \"f\") (spread (id \"a\")))))"

#guard sexp .script "({...a})" ==
  some "(script (expr (object (spread (id \"a\")))))"

#guard sexp .script "a?.b.c; (a?.b).c; a?.[0]?.(x, ...y); a?.b(); new a()?.b;" ==
  some "(script (expr (chain (member (member? (id \"a\") \"b\") \"c\"))) (expr (member (chain (member? (id \"a\") \"b\")) \"c\")) (expr (chain (call? (index? (id \"a\") (num 0)) (id \"x\") (spread (id \"y\"))))) (expr (chain (call (member? (id \"a\") \"b\")))) (expr (chain (member? (new (id \"a\")) \"b\"))))"

#guard sexp .script "[...a, b,]; new X(...a); ({...a, b, ...{c: 1}});" ==
  some "(script (expr (array (spread (id \"a\")) (id \"b\"))) (expr (new (id \"X\") (spread (id \"a\")))) (expr (object (spread (id \"a\")) (short \"b\") (spread (object (init (k \"c\") (num 1)))))))"

end Silmaril.Parse.EcmaScript.Sexp.Tests
