module

public import Silmaril.SSA.ControlFlow.Native.Defs
public import Silmaril.SSA.ControlFlow.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Fuel.Thms
import Silmaril.Proofs.SSA.ControlFlow.Native

public section
namespace Silmaril.SSA.ControlFlow.Native
open Silmaril.MLIR
open Silmaril.Semantics.Region
open LambdaRTL.CFG.Cyclic (Transfer runFromFuel runFuel)

variable {Op : Pure.OpSignature} {Label : List Arith.Width → Type} {I O : List Arith.Width}

/-- Fuel and result are unchanged even for cyclic, heterogeneous block signatures. -/
theorem mlir_run (g : CF.Cfg Op Label I O) (eval : Pure.Eval Op) (input : Arith.Env I)
    (n : Nat) (point : Option (CF.Frame Label)) :
    (mlir g eval input).run n point = match point with
      | none => g.run eval n input
      | some p => g.runFrom eval n input p :=
  Proofs.SSA.ControlFlow.Native.mlir_run g eval input n point

theorem mlir_diverges (g : CF.Cfg Op Label I O) (eval : Pure.Eval Op) (input : Arith.Env I) :
    Diverges (mlir g eval input).system Driver.internal (.inl none) ↔ g.Diverges eval input :=
  Proofs.SSA.ControlFlow.Native.mlir_diverges g eval input

variable {V K F α : Type} [DecidableEq V] [DecidableEq K]

/-- Check definition keys only. Multiple branches may name the same target. -/
theorem rtl_checked (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α) (d) :
    rtl? g m = some d ↔ (g.blocks.map Prod.fst).Nodup ∧ rtl g m = d := by
  simp [rtl?]

/-- One unit includes the lookup classifying a missing label as an exit. -/
theorem rtl_run (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α)
    (n : Nat) (p : Transfer V K α) :
    (rtl g m).run n p = runFromFuel m g.blocks n p :=
  Proofs.SSA.ControlFlow.Native.rtl_run g m n p

theorem rtl_entry (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α)
    (n : Nat) (store : V → α) :
    (g.entry.exec m (fun k v σ => some (k, v, σ)) store).bind ((rtl g m).run n) =
      runFuel m g n store :=
  Proofs.SSA.ControlFlow.Native.rtl_entry g m n store

/-- Each native cyclic return comes from a real entry execution and
a first exit of the transfer system, and conversely. -/
theorem rtl_exit (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α)
    (store : V → α) (b : Transfer V K α) :
    b ∈ LambdaRTL.CFG.Cyclic.run (LambdaRTL.CFG.Cyclic.toPartModel m) g store ↔
      ∃ a, g.entry.exec m (fun k v σ => some (k, v, σ)) store = some a ∧
        FirstExit (rtl g m).system Driver.internal (.inl a) [] (.inr b) :=
  Proofs.SSA.ControlFlow.Native.rtl_exit g m store b

end Silmaril.SSA.ControlFlow.Native
