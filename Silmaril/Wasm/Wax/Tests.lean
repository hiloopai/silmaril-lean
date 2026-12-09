module

import Silmaril.Wasm.Wax.Compile.Defs
import Silmaril.Wasm.Wax.Fold.Defs
meta import Silmaril.Wasm.Wax.Compile.Defs
meta import Silmaril.Wasm.Wax.Fold.Defs

/-! # Wax regression tests

Golden binaries are the output of the reference compiler `wax` 0.3.0 on the same source
with its `name` custom section removed (`tests/wax/differential.py` re-checks the whole
corpus against the release binary and `wasm-tools`).
-/

namespace Silmaril.Wasm.Wax.Tests

meta section

open Silmaril.Wasm.Wax

def bytesOf (r : Except String ByteArray) : Option (List UInt8) :=
  r.toOption.map (·.toList)

def accepts (s : String) : Bool := (parseString s).toOption.isSome
def compiles (s : String) : Bool := (compileString s).toOption.isSome
def errorOf {α : Type} (r : Except String α) : String :=
  match r with | .error e => e | .ok _ => ""

/-! ## The announcement's examples -/

def addSrc : String :=
  "#[export = \"add\"]\nfn add(x: i32, y: i32) -> i32 {\n    x + y;\n}\n"

-- "Compiling the Wax version gives the seven bytes above, byte for byte."
#guard bytesOf (compileString addSrc) == some
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f,
   0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x07, 0x07, 0x01, 0x03, 0x61, 0x64, 0x64, 0x00, 0x00,
   0x0a, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6a, 0x0b]

-- The same seven-byte body: no locals, local.get 0, local.get 1, i32.add, end.
#guard ((bytesOf (compileString addSrc)).map (·.drop 34)) == some [0x00, 0x20, 0x00, 0x20, 0x01, 0x6a, 0x0b]

-- The byte parser agrees with the string parser on UTF-8 input.
#guard bytesOf (compileBytes addSrc.toUTF8) == bytesOf (compileString addSrc)

def sumSrc : String :=
  "type list = { value: i32, next: &?list };\n\n#[export = \"sum\"]\nfn sum(l: &?list) -> i32 {\n" ++
  "    let total: i32 = 0;\n    while l is &list {\n        total += l.value;\n" ++
  "        l = l.next;\n    }\n    total;\n}\n"

#guard bytesOf (compileString sumSrc) == some
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x0e, 0x02, 0x5f, 0x02, 0x7f, 0x00,
   0x63, 0x00, 0x00, 0x60, 0x01, 0x63, 0x00, 0x01, 0x7f, 0x03, 0x02, 0x01, 0x01, 0x07, 0x07,
   0x01, 0x03, 0x73, 0x75, 0x6d, 0x00, 0x00, 0x0a, 0x2c, 0x01, 0x2a, 0x01, 0x01, 0x7f, 0x41,
   0x00, 0x21, 0x01, 0x03, 0x40, 0x20, 0x00, 0xfb, 0x14, 0x00, 0x04, 0x40, 0x20, 0x01, 0x20,
   0x00, 0xfb, 0x02, 0x00, 0x00, 0x6a, 0x21, 0x01, 0x20, 0x00, 0xfb, 0x02, 0x00, 0x01, 0x21,
   0x00, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x01, 0x0b]

def stringEqualSrc : String :=
  "type bytes = [mut i8];\n#[export]\nfn caml_string_equal(p1: &eq, p2: &eq) -> &eq {\n" ++
  "    if p1 == p2 {\n        return 1 as &i31;\n    }\n    let s1 = p1 as &bytes;\n" ++
  "    let s2 = p2 as &bytes;\n    let len = s1.length();\n    if len != s2.length() {\n" ++
  "        return 0 as &i31;\n    }\n    let i = 0;\n    while i <s len : (i += 1) {\n" ++
  "        if s1[i] as i32_u != s2[i] as i32_u {\n            return 0 as &i31;\n        }\n" ++
  "    }\n    1 as &i31;\n}\n"

#guard bytesOf (compileString stringEqualSrc) == some
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x0d, 0x02, 0x5e, 0x78, 0x01, 0x60,
   0x02, 0x64, 0x6d, 0x64, 0x6d, 0x01, 0x64, 0x6d, 0x03, 0x02, 0x01, 0x01, 0x07, 0x15, 0x01,
   0x11, 0x63, 0x61, 0x6d, 0x6c, 0x5f, 0x73, 0x74, 0x72, 0x69, 0x6e, 0x67, 0x5f, 0x65, 0x71,
   0x75, 0x61, 0x6c, 0x00, 0x00, 0x0a, 0x6c, 0x01, 0x6a, 0x02, 0x02, 0x64, 0x00, 0x02, 0x7f,
   0x20, 0x00, 0x20, 0x01, 0xd3, 0x04, 0x40, 0x41, 0x01, 0xfb, 0x1c, 0x0f, 0x0b, 0x20, 0x00,
   0xfb, 0x16, 0x00, 0x21, 0x02, 0x20, 0x01, 0xfb, 0x16, 0x00, 0x21, 0x03, 0x20, 0x02, 0xfb,
   0x0f, 0x21, 0x04, 0x20, 0x04, 0x20, 0x03, 0xfb, 0x0f, 0x47, 0x04, 0x40, 0x41, 0x00, 0xfb,
   0x1c, 0x0f, 0x0b, 0x41, 0x00, 0x21, 0x05, 0x03, 0x40, 0x20, 0x05, 0x20, 0x04, 0x48, 0x04,
   0x40, 0x20, 0x02, 0x20, 0x05, 0xfb, 0x0d, 0x00, 0x20, 0x03, 0x20, 0x05, 0xfb, 0x0d, 0x00,
   0x47, 0x04, 0x40, 0x41, 0x00, 0xfb, 0x1c, 0x0f, 0x0b, 0x20, 0x05, 0x41, 0x01, 0x6a, 0x21,
   0x05, 0x0c, 0x01, 0x0b, 0x0b, 0x41, 0x01, 0xfb, 0x1c, 0x0b]

-- The WAT output exists and is certified (read back to the same module).
#guard (watOfString sumSrc).toOption.isSome
#guard (watOfString stringEqualSrc).toOption.isSome

/-! ## Folded structure of the lowered code

The lowered bodies are flattenings of well-formed instruction forests
(`Fold.moduleStackable_sound`), i.e. tree-shaped like the Wax source. -/

def stackableOf (s : String) : Option Bool :=
  ((parseString s).bind lower).toOption.map Fold.moduleStackable

#guard stackableOf addSrc == some true
#guard stackableOf sumSrc == some true
#guard stackableOf stringEqualSrc == some true
#guard stackableOf "fn f(a: i32) -> i32 { let x = a * 2; if x >s 1 => i32 { x; } else { -x; } }" == some true
-- A statement between two operands is not tree-shaped (Wax would need a hole `_`).
#guard (Fold.stackable (Fold.wasmArity {}) [.intConst .i32 1, .nop, .intConst .i32 2,
  .intBinOp .i32 .add] 0) == false

/-! ## Equivalences

`while` and compound assignment are abbreviations (`lower_of_moduleSugarEq`); the
lowering also identifies programs that are not sugar-equivalent. -/

def sameBinary (a b : String) : Bool :=
  match compileString a, compileString b with
  | .ok x, .ok y => x.toList == y.toList
  | _, _ => false

-- Sugar: `while` against its `lower_while` expansion, `+=` against `x = x + e`.
#guard sameBinary "fn f(n: i32) { let i = 0; while i <s n : (i += 1) { nop; } }"
  "fn f(n: i32) { let i = 0; 'l: loop { if i <s n { nop; i = i + 1; br 'l; } } }"
-- An empty block type `()` is the omitted one.
#guard sameBinary "fn f() -> i32 { do () { 1 } }" "fn f() -> i32 { do { 1 } }"
#guard sameBinary "fn f(c: i32) -> i32 { if c => () { 1; } else { 2; } }"
  "fn f(c: i32) -> i32 { if c { 1; } else { 2; } }"
#guard sameBinary "fn f() -> i32 { loop () { 4; } }" "fn f() -> i32 { loop { 4; } }"
-- `(e as i32) as i64_s` with `e : i64` is `i64.extend32_s`, as upstream (not unsigned).
#guard sameBinary "fn f(x: i64) -> i64 { (x as i32) as i64_s; }"
  "fn f(x: i64) -> i64 { x.extend32_s(); }"
#guard !sameBinary "fn f(x: i64) -> i64 { (x as i32) as i64_u; }"
  "fn f(x: i64) -> i64 { x.extend32_s(); }"
-- Not sugar: renaming locals, literal spelling, inferred annotations.
#guard sameBinary "fn f(x: i32) -> i32 { x; }" "fn f(y: i32) -> i32 { y; }"
#guard sameBinary "fn f() -> i32 { 16; }" "fn f() -> i32 { 0x10; }"
#guard sameBinary "fn f() -> i32 { let a = 1; a; }" "fn f() -> i32 { let a: i32 = 1; a; }"
#guard sameBinary "fn f(c: i32) -> i32 { if c { 1; } else { 2; } }"
  "fn f(c: i32) -> i32 { if c => i32 { 1; } else { 2; } }"
-- The function's own name is not in the binary either (no `name` section).
#guard sameBinary "fn f() {}" "fn g() {}"
-- But exported names are.
#guard !sameBinary "#[export] fn f() {}" "#[export] fn g() {}"

/-! ## Lexical and syntactic boundaries -/

-- Strict UTF-8: a stray byte, an overlong encoding, an encoded surrogate.
#guard (parseBytes ⟨#[0x2f, 0x2f, 0xff]⟩).toOption.isNone
#guard (parseBytes ⟨#[0x2f, 0x2f, 0xc0, 0xaf]⟩).toOption.isNone
#guard (parseBytes ⟨#[0x2f, 0x2f, 0xed, 0xa0, 0x80]⟩).toOption.isNone
-- Non-ASCII text is fine in comments and strings; a byte-order mark is not a token.
#guard (parseBytes "// é\nfn f() { _ = \"😀\"; }".toUTF8).toOption.isSome
#guard (parseBytes ⟨#[0xef, 0xbb, 0xbf] ++ "fn f() {}".toUTF8.data⟩).toOption.isNone

#guard accepts "fn f() { /* nested /* comment */ */ }"
#guard !accepts "fn f() { /* unterminated }"
#guard accepts "type point = { x: i32, y: i32, };\nfn add(a: i32, b: i32,) -> i32 { a + b; }"
#guard accepts "fn f() { let c = '\\x41'; let d = '\\u{1F600}'; let e = '\\''; }"
#guard !accepts "fn f() { let c = '\\x80'; }"
#guard !accepts "fn f() { _ = \"\\u{D800}\"; }"
-- Comparisons are non-associative; `&` binds tighter than `==` (Rust order).
#guard !accepts "fn f() -> i32 { 1 < 2 < 3; }"
#guard (parseString "fn f() { a & b == c; }").toOption.map (·.length) == some 1
-- A statement needs `;` unless it ends the block or is block-shaped.
#guard !accepts "fn f() { x = 1 y = 2; }"
#guard accepts "fn f() { if 1 { } x = 1 }"

-- Constructs outside the fragment are rejected with an explicit message.
#guard (errorOf (parseString "memory m: i32 [1];")).startsWith "0: unsupported"
#guard ((errorOf (parseString "fn f() { try { } catch [] }")).splitOn "unsupported").length > 1
#guard ((errorOf (parseString "fn f() { _ = i64::add128(1, 2, 3, 4); }")).splitOn "unsupported").length > 1

/-! ## Typing and lowering boundaries -/

#guard !compiles "fn f(x: i32, y: f64) -> i32 { x + y; }"
#guard !compiles "const c: i32 = 0x1_0000_0000;"
#guard compiles "const c: i64 = 0x1_0000_0000;"
#guard !compiles "type t = { x: i32 };\nfn f(p: &t) { p.x = 1; }"
#guard !compiles "type a = { x: i32 };\ntype b : a = { x: i32 };"
#guard compiles "type a = open { x: i32 };\ntype b : a = { x: i32 };"
#guard !compiles "const k: i32 = 1;\nfn f() { k = 2; }"
-- A packed field needs an explicit extension.
#guard !compiles "type t = { b: i8 };\nfn f(p: &t) -> i32 { p.b; }"
#guard compiles "type t = { b: i8 };\nfn f(p: &t) -> i32 { p.b as i32_s; }"

/-! ### Types and aliases share one namespace, each name bound once

The four sources are the `gc` corpus cases `reject_dup_type`, `reject_dup_alias`,
`reject_dup_alias_type` and `reject_dup_rec_member` (#8456), each with the reference's
diagnostic. -/

#guard errorOf (compileString
    "type point = { x: i32 };\ntype point = { x: i64 };\n#[export = \"f\"] fn f() {}") ==
  "A type named 'point' is already bound."
#guard errorOf (compileString "type word = i32;\ntype word = i64;\n#[export = \"f\"] fn f() {}") ==
  "A type alias named 'word' is already bound."
#guard errorOf (compileString
    "type word = i32;\ntype word = fn() -> i32;\n#[export = \"f\"] fn f() {}") ==
  "A type named 'word' is already bound."
#guard errorOf (compileString
    ("type node = fn();\nrec { type leaf = fn(); type node = fn() -> i32; }\n" ++
      "#[export = \"f\"] fn f() {}")) ==
  "A type named 'node' is already bound."
-- The type comes first, and the clash is still reported as a type, at the alias.
#guard errorOf (compileString "type word = fn() -> i32;\ntype word = i32;\nfn f() {}") ==
  "A type named 'word' is already bound."
-- Within one `rec` group.
#guard errorOf (compileString "rec { type a = fn(); type a = fn() -> i32; }\nfn f() {}") ==
  "A type named 'a' is already bound."
-- Aliases are registered before types, so a repeated alias is reported first.
#guard errorOf (compileString
    "type t = fn();\ntype t = fn() -> i32;\ntype w = i32;\ntype w = i64;\nfn f() {}") ==
  "A type alias named 'w' is already bound."
-- Reserved names are still rejected first.
#guard errorOf (compileString "type i32 = fn();\ntype i32 = fn();\nfn f() {}") ==
  "'i32' is a reserved built-in type name."
-- Controls: distinct names, in and across `rec` groups and aliases, are accepted.
#guard compiles
  "type point = { x: i32 };\ntype point2 = { x: i64 };\n#[export = \"f\"] fn f() {}"
#guard compiles "type word = i32;\ntype dword = i64;\nfn f(a: word, b: dword) -> word { a; }"
#guard compiles "type word = i32;\ntype wordfn = fn() -> i32;\nfn f() {}"
#guard compiles "type node = fn();\nrec { type leaf = fn(); type tree = fn() -> i32; }\nfn f() {}"
-- Functions and globals are another namespace.
#guard compiles "type t = fn();\nfn t() {}"

/-! ### Calls through references (`call_ref`) are outside the fragment

A local (here a parameter) of function-reference type used as a callee is reported as
unsupported, in statement position and as a `let` initializer, instead of exhausting the
fuel ("too deeply nested"). The reference compiler accepts these (`call_ref`); the fragment's
subset does not include them. -/

def callRefMsg : String :=
  "unsupported: calls through references (call_ref) are outside the fragment"

#guard errorOf (compileString
    "type ft = fn(i32) -> i32;\nfn run(g: &ft, a: i32) -> i32 { g(a) }") == callRefMsg
#guard errorOf (compileString "type ft = fn() -> i32;\nfn run(g: &ft) -> i32 { g() }") ==
  callRefMsg
#guard errorOf (compileString
    "type ft = fn(i32) -> i32;\nfn run(g: &ft, a: i32) -> i32 { let y = g(a); y + 1 }") ==
  callRefMsg
-- An unbound callee is unknown, not "too deeply nested".
#guard errorOf (compileString "fn run() -> i32 { nosuch(1) }") == "unknown function 'nosuch'"
-- Controls: direct calls of defined functions, in statement and `let` position.
#guard compiles "fn inc(x: i32) -> i32 { x + 1 }\nfn run(a: i32) -> i32 { let y = inc(a); inc(y) }"
#guard compiles "fn inc(x: i32) -> i32 { x + 1 }\nfn run(a: i32) -> i32 { inc(inc(a)) }"

end

end Silmaril.Wasm.Wax.Tests
