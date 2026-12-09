module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with numeric globals: pinned text

A Wax source with eight module-level bindings, `const` (immutable) or `let` (mutable), covering
each of `i32`, `i64`, `f32`, `f64` in both mutabilities at boundary and NaN bit patterns, and one
exported function returning `7`. Alongside it is the text `compileWat {} .plain` prints for it today
(executable evidence in `Global/Tests.lean`). The spelling is Wax's own (`$g_0` identifiers,
inline `export`, `f32.const -0.0`, `f64.const 1.0`), not the canonical Core printer's. The
source → text stage is a named staged hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Global

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def globalSrc : String :=
  "type t_0 = fn() -> i32;\n" ++
    "const g_0: i32 = 2147483648;\nlet g_1: i32 = 4294967295;\n" ++
    "let g_2: i64 = 18446744073709551615;\nconst g_3: i64 = 9223372036854775808;\n" ++
    "const g_4: f32 = -0.0;\nlet g_5: f32 = nan:0x400001;\n" ++
    "let g_6: f64 = -nan:0x1;\nconst g_7: f64 = 1.0;\n" ++
    "#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    7;\n}\n"

/-- The text `compileWat {} .plain` prints for `globalSrc` (pinned by executable evidence). -/
def globalWat : String :=
  "(type $t_0 (func (result i32)))\n" ++
    "(global $g_0 i32\n  i32.const 2147483648\n)\n" ++
    "(global $g_1 (mut i32)\n  i32.const 4294967295\n)\n" ++
    "(global $g_2 (mut i64)\n  i64.const 18446744073709551615\n)\n" ++
    "(global $g_3 i64\n  i64.const 9223372036854775808\n)\n" ++
    "(global $g_4 f32\n  f32.const -0.0\n)\n" ++
    "(global $g_5 (mut f32)\n  f32.const nan:0x400001\n)\n" ++
    "(global $g_6 (mut f64)\n  f64.const -nan:0x1\n)\n" ++
    "(global $g_7 f64\n  f64.const 1.0\n)\n" ++
    "(func $f_0 (export \"run\") (type $t_0) (result i32)\n  i32.const 7\n)\n"

/-- One Wax global field: identifier, value type tree, constant opcode and literal. -/
def globalField (id : String) (ty : Text.SExp) (op lit : String) : Text.SExp :=
  L [K "global", .atom (.id id), ty, K op, K lit]

/-- The production lexer's tree for `globalWat`. -/
def globalTree : Text.SExp :=
  doc [L [K "type", .atom (.id "t_0"), L [K "func", L [K "result", K "i32"]]],
    globalField "g_0" (K "i32") "i32.const" "2147483648",
    globalField "g_1" (L [K "mut", K "i32"]) "i32.const" "4294967295",
    globalField "g_2" (L [K "mut", K "i64"]) "i64.const" "18446744073709551615",
    globalField "g_3" (K "i64") "i64.const" "9223372036854775808",
    globalField "g_4" (K "f32") "f32.const" "-0.0",
    globalField "g_5" (L [K "mut", K "f32"]) "f32.const" "nan:0x400001",
    globalField "g_6" (L [K "mut", K "f64"]) "f64.const" "-nan:0x1",
    globalField "g_7" (K "f64") "f64.const" "1.0",
    L [K "func", .atom (.id "f_0"), L [K "export", .atom (.str [114, 117, 110])],
      L [K "type", .atom (.id "t_0")], L [K "result", K "i32"], K "i32.const", K "7"]]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `globalWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatGlobal : Prop :=
  Pipeline.compileWat {} .plain globalSrc.toUTF8 = .ok globalWat

end Silmaril.Wasm.Wax.Full.CoreWat.Global
