module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs

@[expose] public section

/-! # The production elaboration output of the `() → i64` literal body

* `constI64ElabFinalStore`: three roots holding `i64`. They are the function's result cell (0),
  the literal's cell (1, set to `i64` by the ascription's check), and the ascription's fresh
  result cell (2).
* `constI64ElabTyped b lo lop li lc`: the typed body, `typedI64Lit` with:
  - the `-` operator at `lop`;
  - the leaf and the negation on cell 1;
  - the ascription on cell 2;
  - every hint empty.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The store after the body. -/
def constI64ElabFinalStore : Store :=
  { nodes := #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
      .root (.valtype ⟨.i64, none⟩)] }

/-- The typed body production elaboration returns. -/
def constI64ElabTyped (b : BitVec 64) (lo lop li lc : Loc) : TypedInstr :=
  typedI64Lit b ⟨.neg, lop⟩ ⟨#[1], lo⟩ ⟨#[1], li⟩ ⟨#[2], lc⟩ {} {} {}

end Silmaril.Wasm.Wax.Full.Decompile.Param
