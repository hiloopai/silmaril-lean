module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # The constant literal elaboration stage

This proof stops at the first production elaboration step for the generated `constI32(7)`
literal. It does not invoke module checks, environment collection, or function finalization.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Convert

def unusedRec : Instr Loc → ElabM TypedInstr := fun _ => fail Loc.dummy "unused"

def unusedCheck : IValType → Instr Loc → ElabM TypedInstr :=
  fun _ _ => fail Loc.dummy "unused"

/-- The generated `constI32(7)` literal creates cell `0` with its numeric type. -/
theorem elab_constI32_seven_stage :
    Elab.run {} (Elab.elabDescWith {} unusedRec unusedCheck
      (intLit .i32 (BitVec.ofInt 32 7))) =
      .ok (.mk (.int (toString ((BitVec.ofInt 32 7).toInt.toNat)))
        { cells := #[0], loc := Loc.dummy } {},
        { nodes := #[.root (Literal.intType (toString ((BitVec.ofInt 32 7).toInt.toNat)))],
          collects := #[] }) := by
  change Except.ok (_, _) = _
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
