module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # The first constant-tree lowering seam witness

This isolates the exact body-stage equation after elaboration has produced the generated first
parameter access. The module driver and elaboration witness remain separate obligations.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Lower

def paramAnnot : Annot := { cells := #[0], loc := Loc.dummy }

def paramInstr : TypedInstr := Instr.mk (.get ⟨"x_0", Loc.dummy⟩) paramAnnot {}

def paramTyping : Typing := { store := { nodes := #[.root (.valtype ⟨.i32, none⟩)] } }

def paramState : LState := { locals := [("x_0", "x_0")] }

def paramRec : TypedInstr → LowerM (List Target.TInstr) := fun _ => pure []

/-- Production `lowerDescWith` lowers the generated first parameter access exactly. -/
theorem lower_param0_stage :
    ((Lower.lowerDescWith [] paramRec paramInstr).run paramTyping).run paramState =
      .ok ([@Target.Instr.localGet Target.Spelling.text (.id "x_0")], paramState) := by
  change Except.ok ([@Target.Instr.localGet Target.Spelling.text (.id "x_0")], paramState) = _
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
