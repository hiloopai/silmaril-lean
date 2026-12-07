module

import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Executable regression tests: numeric bodies

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `NumericBody.numericFunctionsExports_canonicalReadback`.
* A two-function module whose bodies use every added family round-trips exactly through
  production `canonicalReadback?` (compared by `repr`). The families are a float comparison,
  `eqz`, float unary operators, integer unary operators (including a printer-named sign
  extension), conversions and a direct call, inside `block` and `if`.
* **The printer-name bound.** `i32.extend32_s` (`intUnOp .i32 (.extend .i32)`) has no production
  name, so the canonical builder fails and `canonicalReadback?` returns `none`. It is outside
  the profile.
* **`select`.** Untyped `select` is outside this profile. With the canonical parser's untyped
  `select` arm (`SelectParse`), production `parseCanonicalWith?` reads its canonical tree back
  as the module. This is executable only; nothing about it is proved in this profile.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.NumericBodyTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def i32 : ValType := .num (.int .i32)
def i64 : ValType := .num (.int .i64)
def f64 : ValType := .num (.float .f64)

def ds : List NumericDecl := [([f64, i64], [i32]), ([i32], [i64])]

def f0 : Func :=
  ⟨⟨0⟩, [i32], [.localGet ⟨0⟩, .floatUnOp .f64 .sqrt, .floatConst .f64 0x4000000000000000,
    .floatRelOp .f64 .lt,
    .if_ (.value i32)
      [.localGet ⟨1⟩, .convert .wrap, .intUnOp .i32 .popcnt]
      [.block (.value i32) [.localGet ⟨1⟩, .intUnOp .i64 (.extend .i32), .intTestOp .i64 .eqz]],
    .localTee ⟨2⟩, .call ⟨1⟩, .convert .wrap]⟩

def f1 : Func :=
  ⟨⟨1⟩, [], [.localGet ⟨0⟩, .intUnOp .i32 (.extend .i8), .convert (.extend .signed)]⟩

def m : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule ds [] [] [] [f0, f1]
    [⟨"f0", .func ⟨0⟩⟩, ⟨"f1", .func ⟨1⟩⟩]

#guard (canonicalReadback? m).map reprStr == some (reprStr m)

-- The printer-name bound: `i32.extend32_s` has no production name.
def bad : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32], [i32])] [] [] []
    [⟨⟨0⟩, [], [.localGet ⟨0⟩, .intUnOp .i32 (.extend .i32)]⟩] []

#guard (canonicalReadback? bad).isNone

-- Untyped `select`, outside this profile: the canonical fast path reads it back.
def sel : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32], [i32])] [] [] []
    [⟨⟨0⟩, [], [.localGet ⟨0⟩, .intConst .i32 1, .localGet ⟨0⟩, .select none]⟩] []

#guard match Wat.moduleSyntax? sel with
  | some x => (Wat.parseCanonicalWith? .extended x).map reprStr == some (reprStr sel)
  | none => false

end

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.NumericBodyTests
