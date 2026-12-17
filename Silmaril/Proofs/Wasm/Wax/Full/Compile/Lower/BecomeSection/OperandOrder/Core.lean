module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeSection.OperandOrder.Core.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeSection.OperandOrder.Core

open Silmaril.Wasm.Validation
open Silmaril.Wasm.Wax.Full.Lower.BecomeSection.OperandOrder.Core

theorem ordered {C : Context} {is : List Silmaril.Wasm.Instr} {ts : List CValType}
    (h : List.Forall₂ (fun i t => InstrOk C i (.plain [] [t]) ∧ TyOk C.toTypeCtx t) is ts) :
    InstrsOk C is (.plain [] ts) := by
  induction h with
  | nil => exact .nil
  | @cons i t is ts one _ ih =>
    have ok : ResultOk C.toTypeCtx [t] := by simpa [ResultOk] using one.2
    exact InstrsOk.cons one.1 (by simp) (InstrsOk.frame ih ok)

private theorem typed {C : Context} {i : Silmaril.Wasm.Instr} {t : CValType} (h : Leaf C i t) :
    InstrOk C i (.plain [] [t]) ∧ TyOk C.toTypeCtx t := by
  cases h with
  | get found ok => exact ⟨.variable (.localGet found), ok⟩
  | int w bits => exact ⟨.numeric (.intConst w bits), .num _⟩
  | float w bits => exact ⟨.numeric (.floatConst w bits), .num _⟩

theorem leaves {C : Context} {is : List Silmaril.Wasm.Instr} {ts S : List CValType}
    (h : List.Forall₂ (Leaf C) is ts) (ok : ResultOk C.toTypeCtx S) :
    InstrsOk C is (.plain S (S ++ ts)) := by
  have seq := ordered (h.imp (fun _ _ hi => typed hi))
  simpa only [List.append_nil] using InstrsOk.frame seq ok

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeSection.OperandOrder.Core
