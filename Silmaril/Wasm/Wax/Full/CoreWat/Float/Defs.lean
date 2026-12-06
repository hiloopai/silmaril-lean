module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with float constants: pinned text

A two-function Wax source returning the f32 NaN with sign set and payload 1, and f64 negative
zero, with the text production `compileWat {} .plain` prints for it today (executable evidence in
`Float/Tests.lean`). The spelling is Wax's own (`f32.const -nan:0x1`, `f64.const -0.0`), not the
canonical Core printer's (`-0x0p+0` for the second). The source → text stage is a named staged
hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Float

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def floatSrc : String :=
  "type t_0 = fn() -> f32;\ntype t_1 = fn() -> f64;\n#[export = \"nan\"]\n" ++
    "fn f_0: t_0() -> f32 {\n    -nan:0x1;\n}\n#[export = \"negzero\"]\n" ++
    "fn f_1: t_1() -> f64 {\n    -0.0;\n}\n"

/-- The text `compileWat {} .plain` prints for `floatSrc` (pinned by executable evidence). -/
def floatWat : String :=
  "(type $t_0 (func (result f32)))\n(type $t_1 (func (result f64)))\n" ++
    "(func $f_0 (export \"nan\") (type $t_0) (result f32)\n  f32.const -nan:0x1\n)\n" ++
    "(func $f_1 (export \"negzero\") (type $t_1) (result f64)\n  f64.const -0.0\n)\n"

/-- The production lexer's tree for `floatWat`. -/
def floatTree : Text.SExp :=
  doc [L [K "type", .atom (.id "t_0"), L [K "func", L [K "result", K "f32"]]],
    L [K "type", .atom (.id "t_1"), L [K "func", L [K "result", K "f64"]]],
    L [K "func", .atom (.id "f_0"), L [K "export", .atom (.str [110, 97, 110])],
      L [K "type", .atom (.id "t_0")], L [K "result", K "f32"], K "f32.const", K "-nan:0x1"],
    L [K "func", .atom (.id "f_1"),
      L [K "export", .atom (.str [110, 101, 103, 122, 101, 114, 111])],
      L [K "type", .atom (.id "t_1")], L [K "result", K "f64"], K "f64.const", K "-0.0"]]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `floatWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatFloat : Prop :=
  Pipeline.compileWat {} .plain floatSrc.toUTF8 = .ok floatWat

end Silmaril.Wasm.Wax.Full.CoreWat.Float
