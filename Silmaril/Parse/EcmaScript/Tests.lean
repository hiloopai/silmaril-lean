module

import Silmaril.Parse.EcmaScript.Thms
meta import Silmaril.Parse.EcmaScript.Defs

/-!
# Examples for the ECMAScript Script/Module slice

Each `#guard` runs the byte parser. `accepts`/`rejects` check acceptance; `tree`
pins the exact syntax tree. Section headings name the ECMA-262 (17th edition)
clauses whose boundaries are tested.
-/

namespace Silmaril.Parse.EcmaScript.Tests

open Silmaril.Parse.EcmaScript

def run (goal : Goal) (src : String) : Option Program := parse? goal src.toUTF8.data.toList

def accepts (goal : Goal) (src : String) : Bool := (run goal src).isSome

def rejects (goal : Goal) (src : String) : Bool := (run goal src).isNone

def script (src : String) (body : List Stmt) : Bool := run .script src == some (.script body)

def module (src : String) (body : List ModuleItem) : Bool := run .module src == some (.module body)

/-- The error position, when the parser rejects. -/
def errorPos (goal : Goal) (src : String) : Option Nat :=
  match parse goal src.toUTF8 with
  | .ok _ => none
  | .error e => some e.pos

/-! ## Web Tiles: protocol loading (<https://dasl.ing/tiles-protocols.html>) -/

def webTilesExample : String :=
  "try {\n  const protocolApi = await import('/.well-known/web-tiles/some-protocol.js');\n" ++
  "  // Use protocolApi like the JS object it is.\n}\ncatch (err) {\n" ++
  "  // Handle whatever the tile does when this protocol isn't available.\n}\n"

#guard module webTilesExample
  [.stmt (.tryStmt
    [.decl .constDecl [.mk "protocolApi"
      (some (.await (.importCall (.string "/.well-known/web-tiles/some-protocol.js") none)))]]
    (some (.mk (some "err") []))
    none)]

-- Top-level `await` is a Module feature; in a Script it needs an async function.
#guard rejects .script webTilesExample
#guard accepts .script
  "async function load() { try { return await import('/.well-known/web-tiles/x.js') } catch (e) { return null } }"
-- `import(…)` itself is valid in Scripts, with an optional options argument (§13.3.10).
#guard script "import('./m.js', { with: { type: 'json' } }).then(m => m.default)"
  [.expr (.call
    (.member (.importCall (.string "./m.js")
      (some (.object [.init (.name "with") (.object [.init (.name "type") (.string "json")])])))
      "then")
    [.expr (.arrow false ["m"] (.expr (.member (.ident "m") "default")))])]
#guard rejects .script "new import('x')"
#guard rejects .script "import.meta"
#guard module "import.meta.url" [.stmt (.expr (.member .importMeta "url"))]

/-! ## Automatic semicolon insertion (§12.10) -/

#guard script "a\n++b" [.expr (.ident "a"), .expr (.update .inc true (.ident "b"))]
#guard script "a = b\n(c)" [.expr (.assign .assign (.ident "a") (.call (.ident "b") [.expr (.ident "c")]))]
#guard script "function f() { return\n1 }"
  [.function (.mk (some "f") false [] [.returnStmt none, .expr (.number "1")])]
#guard rejects .script "throw\n1"
#guard rejects .script "x y"
#guard rejects .script "if (a) b else c"
#guard accepts .script "if (a) b\nelse c"
#guard rejects .script "async\n(a) => a"
#guard rejects .script "x\n=> 1"
#guard script "async\nfunction f() {}"
  [.expr (.ident "async"), .function (.mk (some "f") false [] [])]
#guard accepts .script "x => {}\n(1)"
#guard rejects .script "x => {}(1)"

/-! ## Operators and precedence (§13.4–§13.16) -/

#guard rejects .script "a ?? b || c"
#guard rejects .script "a || b ?? c"
#guard accepts .script "(a ?? b) || c; a ?? (b || c)"
#guard script "a || b && c"
  [.expr (.logical .or (.ident "a") (.logical .and (.ident "b") (.ident "c")))]
#guard rejects .script "-x ** 2"
#guard script "2 ** 3 ** 2"
  [.expr (.binary .exp (.number "2") (.binary .exp (.number "3") (.number "2")))]
#guard script "a - b - c"
  [.expr (.binary .sub (.binary .sub (.ident "a") (.ident "b")) (.ident "c"))]
#guard script "a + b * c << d"
  [.expr (.binary .shl (.binary .add (.ident "a") (.binary .mul (.ident "b") (.ident "c")))
    (.ident "d"))]
#guard script "a ? b : c ? d : e"
  [.expr (.conditional (.ident "a") (.ident "b") (.conditional (.ident "c") (.ident "d") (.ident "e")))]
#guard script "x = y = z"
  [.expr (.assign .assign (.ident "x") (.assign .assign (.ident "y") (.ident "z")))]
#guard script "x+++y"
  [.expr (.binary .add (.update .inc false (.ident "x")) (.ident "y"))]
#guard script "a, b, c" [.expr (.sequence (.sequence (.ident "a") (.ident "b")) (.ident "c"))]
#guard script "new a.b(1)(2)"
  [.expr (.call (.new (.member (.ident "a") "b") [.expr (.number "1")]) [.expr (.number "2")])]
#guard script "new new X()()" [.expr (.new (.new (.ident "X") []) [])]
#guard script "p.catch(e => e).finally"
  [.expr (.member (.call (.member (.ident "p") "catch")
    [.expr (.arrow false ["e"] (.expr (.ident "e")))]) "finally")]

/-! ## Assignment targets and strict-mode early errors -/

#guard accepts .script "(a) = 1; (a.b) = 2; a[0] += 3; a.b ??= c"
#guard rejects .script "f() = 1"
#guard rejects .script "eval = 1"
#guard rejects .script "arguments++"
#guard rejects .script "delete x"
#guard rejects .script "delete (x)"
#guard accepts .script "delete x.y"
#guard rejects .script "let = 1"
#guard rejects .script "yield = 1"
#guard rejects .script "x = function eval() {}"
#guard rejects .script "(eval) => 1"
#guard rejects .script "function f(a, a) {}"
#guard rejects .script "(a, a) => 1"
#guard rejects .script "({__proto__: 1, '__proto__': 2})"
#guard accepts .script "({__proto__: 1, __proto__})"

/-! ## Declarations and scopes (§14.2.1, §14.3, §15.2.1, §16.1.1) -/

#guard script "var a = 1, b; let c; const d = 2"
  [.decl .varDecl [.mk "a" (some (.number "1")), .mk "b" none],
   .decl .letDecl [.mk "c" none], .decl .constDecl [.mk "d" (some (.number "2"))]]
#guard rejects .script "const d;"
#guard rejects .script "let x; var x;"
#guard accepts .script "var x; var x; function x() {}"
#guard rejects .script "{ function f() {} function f() {} }"
#guard rejects .script "{ let x; { var x } }"
#guard rejects .script "function f(a) { let a }"
#guard rejects .script "try {} catch (e) { let e }"
#guard accepts .script "try {} catch (e) { var e }"
#guard rejects .script "try {}"
#guard rejects .script "if (a) function f() {}"
#guard rejects .script "return"
#guard rejects .script "break"
#guard accepts .script "while (x) { if (y) break; continue }"
#guard rejects .script "while (x) { (() => { break })() }"
#guard rejects .script "while (x) break l"
#guard accepts .script "while (x) break\nl"

/-! ## `await` (§15.8) -/

#guard rejects .script "await = 1"
#guard rejects .script "async function f() { (() => await 1) }"
#guard accepts .script "async function f() { (async () => await 1) }"
#guard accepts .module "await 1; () => 1; if (x) { await y }"
#guard rejects .module "function g() { await 1 }"

/-! ## Imports and exports (§16.2.2, §16.2.3) -/

#guard module "import x, * as ns from 'm'; import {a as b, 'c d' as e} from \"m\"; import 'n'"
  [.importDecl { defaultBinding := some "x", bindings := some (.namespace "ns"), source := "m" },
   .importDecl
     { defaultBinding := none, source := "m",
       bindings := some (.named [{ imported := .name "a", localName := "b" },
         { imported := .string "c d", localName := "e" }]) },
   .importDecl { defaultBinding := none, bindings := none, source := "n" }]
#guard module "export {a as 'x y', b}; export * as q from 'z'; var a, b"
  [.exportDecl (.named [{ localName := .name "a", exported := .string "x y" },
     { localName := .name "b", exported := .name "b" }] none),
   .exportDecl (.star (some (.name "q")) "z"),
   .stmt (.decl .varDecl [.mk "a" none, .mk "b" none])]
#guard accepts .module
  "export var a = 1; export let b = 2; export const c = 3; export function d() {} export async function e() {}"
#guard accepts .module "export default async function () { await 1 }"
#guard accepts .module "export default x => x"
#guard accepts .module "export {'a b'} from 'm'; export {default} from 'm'"
#guard rejects .module "export {'a b'}"
#guard rejects .module "export {default}"
#guard rejects .module "export {a}"
#guard rejects .module "export default 1; export default 2"
#guard rejects .module "export {a as b}; export {c as b}; var a, c"
#guard rejects .module "import x from 'm'; let x"
#guard rejects .module "import {a, a} from 'm'"
#guard rejects .module "import , {e} from 'm'"
#guard rejects .module "import, * as ns from 'm'"
#guard rejects .module "import x {e} from 'm'"
#guard accepts .module "import x, {e} from 'm'; import y, * as ns from 'm'"
#guard rejects .module "import {'w x'} from 'm'"
#guard rejects .module "new import.meta.X()"
#guard rejects .module "import {eval} from 'm'"
#guard rejects .module "function f() {} function f() {}"
#guard accepts .script "function f() {} function f() {}"
#guard rejects .script "import x from 'm'"
#guard rejects .script "export var a"

/-! ## Lexical grammar (§12) -/

#guard script "'\\u{1F600}\\uD83D\\uDE00\\x41\\0\\\nz'"
  [.expr (.string (String.ofList ['😀', '😀', 'A', Char.ofNat 0, 'z']))]
#guard script "1.5e-3 + 0x1Fn"
  [.expr (.binary .add (.number "1.5e-3") (.number "0x1Fn"))]
#guard accepts .script "x = .5 + 0b101 + 0o17 + 0n + 5. + 1e+2 + 0.0; 1..toString()"
#guard rejects .script "01"
#guard rejects .script "08"
#guard rejects .script "3in x"
#guard rejects .script "1.toString()"
#guard rejects .script "'\\1'"
#guard rejects .script "'\\08'"
#guard rejects .script "'\\uD83D'"
#guard rejects .script "x = 'a\nb'"
#guard accepts .script "x = 'a b'"
#guard rejects .script "/* unterminated"
#guard accepts .script "#!/usr/bin/env node\nx"
#guard rejects .script " #!/usr/bin/env node\nx"
#guard accepts .script "﻿x =　 1 /* a\nb */ // c"
#guard rejects .script "a <!-- b"
#guard rejects .script "a-->b"
#guard accepts .module "a-->b"
#guard accepts .script ""
#guard accepts .module ""

/-! ## Optional chains (§13.3.9) -/

#guard script "a?.b.c" [.expr (.optionalChain (.member (.optionalMember (.ident "a") "b") "c"))]
#guard script "(a?.b).c" [.expr (.member (.optionalChain (.optionalMember (.ident "a") "b")) "c")]
#guard script "a?.[0]?.(x, ...y)"
  [.expr (.optionalChain (.optionalCall (.optionalIndex (.ident "a") (.number "0"))
    [.expr (.ident "x"), .spread (.ident "y")]))]
#guard script "a?.b()" [.expr (.optionalChain (.call (.optionalMember (.ident "a") "b") []))]
#guard script "a\n?.b" [.expr (.optionalChain (.optionalMember (.ident "a") "b"))]
#guard script "x ?.5 : 1" [.expr (.conditional (.ident "x") (.number ".5") (.number "1"))]
#guard script "new a()?.b" [.expr (.optionalChain (.optionalMember (.new (.ident "a") []) "b"))]
#guard accepts .module "const api = await import('/.well-known/web-tiles/p.js'); api?.connect?.()"
#guard accepts .script "delete a?.b; a?.b ?? c; import(x)?.then"
#guard rejects .script "new a?.b()"
#guard rejects .script "new a?.()"
#guard rejects .script "a?.b = 1"
#guard rejects .script "a?.b++"
#guard rejects .script "++a?.b"
#guard rejects .script "a?.b += 1"
#guard rejects .script "a?."
#guard rejects .script "a?.1"

/-! ## Spread (§13.2.4, §13.2.5, §13.3.8) -/

#guard script "f(...a, b, ...c,)"
  [.expr (.call (.ident "f") [.spread (.ident "a"), .expr (.ident "b"), .spread (.ident "c")])]
#guard script "new X(...a)" [.expr (.new (.ident "X") [.spread (.ident "a")])]
#guard script "[...a, b]" [.expr (.array [.spread (.ident "a"), .expr (.ident "b")])]
#guard script "({...a, b, ...{c: 1}})"
  [.expr (.object [.spread (.ident "a"), .shorthand "b",
    .spread (.object [.init (.name "c") (.number "1")])])]
#guard rejects .script "f(...)"
#guard rejects .script "f(... , a)"
#guard rejects .script "import(...a)"
#guard rejects .script "[..., a]"
#guard rejects .script "({...})"
#guard rejects .script "...a"
#guard rejects .script "x = ...a"

/-! ## Outside the slice: rejected -/

#guard rejects .module "x = `t`"
#guard rejects .module "x = /re/"
#guard rejects .module "x = [1, , 2]"
#guard rejects .module "({ m() {} })"
#guard rejects .module "({ [k]: 1 })"
#guard rejects .module "function f(a = 1) {}"
#guard rejects .module "function* g() {}"
#guard rejects .module "class A {}"
#guard rejects .module "for (;;) {}"
#guard rejects .module "const [a] = b"
#guard rejects .module "l: x"
#guard rejects .module "import x from 'm' with { type: 'json' }"
#guard rejects .script "café = 1"
#guard rejects .script "\\u0061 = 1"

/-! ## Error positions are byte offsets -/

#guard errorPos .script "a ?? b || c" == some 7
#guard errorPos .script "x = 'é' + 01" == some 11
#guard (match parse .module ⟨#[0x61, 0xFF]⟩ with
  | .error e => e == ⟨0, .utf8⟩
  | .ok _ => false)

end Silmaril.Parse.EcmaScript.Tests
