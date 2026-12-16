module

public import Silmaril.SSA.ControlFlow.Native.Defs
public import Silmaril.SSA.ControlFlow.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Fuel.Thms

public section
namespace Silmaril.Proofs.SSA.ControlFlow.Native
open Silmaril.MLIR
open Silmaril.SSA
open Silmaril.SSA.ControlFlow
open Silmaril.SSA.ControlFlow.Native
open Silmaril.Semantics.Region
open LambdaRTL.CFG.Cyclic (Transfer runFromFuel runFuel)

variable {Op : Pure.OpSignature} {Label : List Arith.Width → Type} {I O : List Arith.Width}

/-- Fuel and result are unchanged even for cyclic, heterogeneous block signatures. -/
theorem mlir_run (g : CF.Cfg Op Label I O) (eval : Pure.Eval Op) (input : Arith.Env I)
    (n : Nat) (point : Option (CF.Frame Label)) :
    (mlir g eval input).run n point = match point with
      | none => g.run eval n input
      | some p => g.runFrom eval n input p := by
  induction n generalizing point with
  | zero => cases point <;> rfl
  | succ n ih =>
    cases point <;>
      simp only [Driver.run, mlir, CF.Cfg.run, CF.Cfg.runFrom, CF.Cfg.runBlock]
    case none =>
      cases edge : g.entry.eval eval (fun term vals => CF.Terminator.eval vals term) input with
      | inl p =>
        simp only [mlir, edge] at ih
        exact ih (some p)
      | inr _ => rfl
    case some p =>
      cases (g.block p.label).eval eval (fun term vals => CF.Terminator.eval vals term)
          (p.args.append input) with
      | inl q => exact ih (some q)
      | inr _ => rfl

theorem mlir_diverges (g : CF.Cfg Op Label I O) (eval : Pure.Eval Op) (input : Arith.Env I) :
    Diverges (mlir g eval input).system Driver.internal (.inl none) ↔ g.Diverges eval input := by
  rw [Driver.diverges_iff _ (fun _ => rfl)]
  simp only [mlir_run, CF.Cfg.Diverges]

variable {V K F α : Type} [DecidableEq V] [DecidableEq K]

/-- One unit includes the lookup classifying a missing label as an exit. -/
theorem rtl_run (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α)
    (n : Nat) (p : Transfer V K α) :
    (rtl g m).run n p = runFromFuel m g.blocks n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Driver.run, rtl, runFromFuel]
    cases LambdaRTL.CFG.Cyclic.step m g.blocks p with
    | none => rfl
    | some s => cases s <;> first | rfl | exact ih _

theorem rtl_entry (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α)
    (n : Nat) (store : V → α) :
    (g.entry.exec m (fun k v σ => some (k, v, σ)) store).bind ((rtl g m).run n) =
      runFuel m g n store := by
  rw [funext (rtl_run g m n)]
  rfl

/-- Each native cyclic return comes from a real entry execution and
a first exit of the transfer system, and conversely. -/
theorem rtl_exit (g : LambdaRTL.CFG V K F) (m : LambdaRTL.Model F Option α)
    (store : V → α) (b : Transfer V K α) :
    b ∈ LambdaRTL.CFG.Cyclic.run (LambdaRTL.CFG.Cyclic.toPartModel m) g store ↔
      ∃ a, g.entry.exec m (fun k v σ => some (k, v, σ)) store = some a ∧
        FirstExit (rtl g m).system Driver.internal (.inl a) [] (.inr b) := by
  rw [LambdaRTL.CFG.Cyclic.mem_run_iff_runFuel]
  constructor
  · rintro ⟨n, run⟩
    rw [← rtl_entry, Option.bind_eq_some_iff] at run
    obtain ⟨a, entry, result⟩ := run
    exact ⟨a, entry, (Driver.exit_iff ..).mpr ⟨b, n, rfl, rfl, result⟩⟩
  · rintro ⟨a, entry, path⟩
    obtain ⟨b', n, eq, _, result⟩ := (Driver.exit_iff ..).mp path
    cases Sum.inr.inj eq
    exact ⟨n, by rw [← rtl_entry, entry]; exact result⟩

end Silmaril.Proofs.SSA.ControlFlow.Native
