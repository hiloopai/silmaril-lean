module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Executable regression tests: source prefix on the declared-local subprofile

These `#guard`s run production `Convert.decompile`, `Render.render` and `parseString`. They are
executable evidence on samples, not proofs. The theorem is `sourcePrefix_d` in `DFn.Thms`. They
cover decompile, render and parse only: no elaboration, lowering, compilation or semantic claim.

* **Exact text:** the representative renders as
  `let x_2: i32; x_2 = x_0 + x_1; x_2;`, line for line.
* **Parse back:** the representative, and an `i64` sample with two declared locals, writes to
  `x_3`, `x_2` and `x_1`, and a read of `x_3`. Each parses back to the decompiled AST after
  relocation.
* **Read-before-write is excluded:** the `readAfterWrite` condition is false for a read of a
  declared local that no write targets, so no such `DFn` exists. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DFnTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def renderOf (f : DFn) : Option String :=
  match Convert.decompile (dMod f) with
  | .ok a => match Render.render a with
    | .ok s => some s
    | .error _ => none
  | .error _ => none

def parsesBack (f : DFn) : Bool :=
  match RoundTrip.sourcePrefix (dMod f) with
  | .ok p => relocModule Loc.dummy p == xtreesAstL [("run", f.toX)]
  | .error _ => false

def rep : DFn where
  t := .i32
  nl := 1
  ws := [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1))]
  r := ⟨2, by decide⟩
  bounded := by decide
  readAfterWrite := Or.inr (by simp)

def two : DFn where
  t := .i64
  nl := 2
  ws := [(⟨3, by decide⟩, .bin .mul (.param 0) (.param 1)),
    (⟨2, by decide⟩, .bin .sub (.param 1) (.param 0)), (⟨1, by decide⟩, .param 0)]
  r := ⟨3, by decide⟩
  bounded := by decide
  readAfterWrite := Or.inr (by simp)

#guard renderOf rep ==
  some "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    let x_2: i32;\n    x_2 = x_0 + x_1;\n    x_2;\n}\n"
#guard parsesBack rep && parsesBack two
#guard !decide ((⟨2, by decide⟩ : Fin 3).val < 2 ∨
  (⟨2, by decide⟩ : Fin 3) ∈ ([] : List (Fin 3 × OpTree)).map (·.1))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.DFnTests
