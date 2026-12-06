module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with straight-line arithmetic: pinned text

A Wax source with four exported functions whose bodies are arithmetic on literals (`40 + 2`,
`(7 - 3) * 2`, an `i64` product at the 64-bit boundaries, `1.5 - -0.0`), together with the text
`compileWat {} .plain` prints for it today (executable evidence in `Arith/Tests.lean`). Wax emits
each body as a straight-line sequence of constants and binary operators. The spelling is Wax's own
(`$f_0` identifiers, inline `export`, `f64.const 1.5`), not the canonical Core printer's. The
source → text stage is a named staged hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Arith

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def arithSrc : String :=
  "type t_0 = fn() -> i32;\ntype t_1 = fn() -> i64;\ntype t_2 = fn() -> f64;\n" ++
    "#[export = \"answer\"]\nfn f_0: t_0() -> i32 {\n    40 + 2;\n}\n" ++
    "#[export = \"chain\"]\nfn f_1: t_0() -> i32 {\n    (7 - 3) * 2;\n}\n" ++
    "#[export = \"wrap\"]\nfn f_2: t_1() -> i64 {\n" ++
    "    18446744073709551615 * 9223372036854775808;\n}\n" ++
    "#[export = \"half\"]\nfn f_3: t_2() -> f64 {\n    1.5 - -0.0;\n}\n"

/-- The text `compileWat {} .plain` prints for `arithSrc` (pinned by executable evidence). -/
def arithWat : String :=
  "(type $t_0 (func (result i32)))\n(type $t_1 (func (result i64)))\n" ++
    "(type $t_2 (func (result f64)))\n" ++
    "(func $f_0 (export \"answer\") (type $t_0) (result i32)\n" ++
    "  i32.const 40\n  i32.const 2\n  i32.add\n)\n" ++
    "(func $f_1 (export \"chain\") (type $t_0) (result i32)\n" ++
    "  i32.const 7\n  i32.const 3\n  i32.sub\n  i32.const 2\n  i32.mul\n)\n" ++
    "(func $f_2 (export \"wrap\") (type $t_1) (result i64)\n" ++
    "  i64.const 18446744073709551615\n  i64.const 9223372036854775808\n  i64.mul\n)\n" ++
    "(func $f_3 (export \"half\") (type $t_2) (result f64)\n" ++
    "  f64.const 1.5\n  f64.const -0.0\n  f64.sub\n)\n"

/-- One Wax type field `(type $id (func (result r)))`. -/
def typeField (id r : String) : Text.SExp :=
  L [K "type", .atom (.id id), L [K "func", L [K "result", K r]]]

/-- One Wax function field with an inline export, a type use, a result and a flat body. -/
def funcField (id : String) (name : List UInt8) (ty r : String) (body : List String) :
    Text.SExp :=
  L ([K "func", .atom (.id id), L [K "export", .atom (.str name)], L [K "type", .atom (.id ty)],
    L [K "result", K r]] ++ body.map K)

/-- The production lexer's tree for `arithWat`. -/
def arithTree : Text.SExp :=
  doc [typeField "t_0" "i32", typeField "t_1" "i64", typeField "t_2" "f64",
    funcField "f_0" [97, 110, 115, 119, 101, 114] "t_0" "i32"
      ["i32.const", "40", "i32.const", "2", "i32.add"],
    funcField "f_1" [99, 104, 97, 105, 110] "t_0" "i32"
      ["i32.const", "7", "i32.const", "3", "i32.sub", "i32.const", "2", "i32.mul"],
    funcField "f_2" [119, 114, 97, 112] "t_1" "i64"
      ["i64.const", "18446744073709551615", "i64.const", "9223372036854775808", "i64.mul"],
    funcField "f_3" [104, 97, 108, 102] "t_2" "f64"
      ["f64.const", "1.5", "f64.const", "-0.0", "f64.sub"]]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `arithWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatArith : Prop :=
  Pipeline.compileWat {} .plain arithSrc.toUTF8 = .ok arithWat

end Silmaril.Wasm.Wax.Full.CoreWat.Arith
