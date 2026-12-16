module

public import Silmaril.SSA.ControlFlow.Examples.Fragments
public import Silmaril.SSA.ControlFlow.Hoare.Thms
public import Silmaril.SSA.ControlFlow.Native.Thms

public section
namespace Silmaril.Proofs.SSA.ControlFlow.Examples
open Silmaril.SSA.ControlFlow
open Silmaril.SSA.ControlFlow.Examples
open Silmaril.SSA
open Silmaril.MLIR
open Silmaril.Logic.Hoare.Fragment

theorem select_agree (c : Bool) (x y : Word) :
    let v := if c then x else y
    let σ := registers c x y
    selectSSA.run eval 2 (inputs c x y) = some (.cons v .nil) ∧
    LambdaRTL.CFG.Cyclic.runFuel model selectRTL 2 σ =
      some (2, v, LambdaRTL.upd (LambdaRTL.upd σ .scratch (σ .cond)) .result v) ∧
    selectPC.run 2 (16, σ) = some (32, LambdaRTL.upd σ .result v) := by
  cases c <;> refine ⟨?_, rfl, rfl⟩ <;>
    simp [selectSSA, CF.Cfg.run, CF.Cfg.runBlock, inputs, Pure.Code.eval, CF.Terminator.eval,
      Arith.Env.get, Pure.i1] <;> rfl

variable {X : Type} (route : Word → Word ⊕ X)

theorem fragment_agree (a : Input) :
    (fromSSA route).run a = Behavior.done (route (selected a)) ∧
    (fromRTL route).run a = Behavior.done (route (selected a)) ∧
    (fromPC route).run a = Behavior.done (route (selected a)) := by
  obtain ⟨c, x, y⟩ := a
  obtain ⟨ssa, rtl, pc⟩ := select_agree c x y
  refine ⟨?_, ?_, ?_⟩
  · have run := (Native.mlir_run selectSSA eval (inputs c x y) 2 none).trans ssa
    exact Window.driver_done (fun env => route (env.get .here)) run
  · rw [← Native.rtl_entry, Option.bind_eq_some_iff] at rtl
    obtain ⟨packet, entry, run⟩ := rtl
    simp only [fromRTL, entry]
    exact Window.driver_done (fun out => route out.2.1) run
  · exact Window.driver_done (fun out => route (out.2 .result)) pc

/-- Replacing the SSA fragment by its register-transfer implementation
preserves the entire behavior under every continuation and exit policy. -/
theorem seq_agree {Y : Type} (next : (Program X).Code Word Y) (a : Input) :
    (Algebra.seq (fromSSA route) next).run a = (Algebra.seq (fromRTL route) next).run a ∧
    (Algebra.seq (fromRTL route) next).run a = (Algebra.seq (fromPC route) next).run a := by
  obtain ⟨ssa, rtl, pc⟩ := fragment_agree route a
  change ((fromSSA route).run a).andThen next.run = ((fromRTL route).run a).andThen next.run ∧
    ((fromRTL route).run a).andThen next.run = ((fromPC route).run a).andThen next.run
  rw [ssa, rtl, pc]
  exact ⟨rfl, rfl⟩

/-- For a nonlocal exit the sequel need not terminate, or even be safe. -/
theorem total_select {Y : Type} (next : (Program X).Code Word Y)
    (p : Set Input) (q : Input → Set (Y ⊕ X)) :
    Silmaril.Logic.Hoare.Typed.TotalCorrectness (Kernel.semantics (fun A : Type => A) X).logic p
      (Algebra.seq (fromSSA route) next) q ↔
      ∀ a ∈ p, Behavior.before next.run False False (· ∈ q a) (route (selected a)) := by
  rw [Interpretation.total_iff]
  apply forall₂_congr
  intro a _
  change (((fromSSA route).run a).andThen next.run).all False False _ ↔ _
  rw [Behavior.all_andThen, (fragment_agree route a).1, Behavior.all_done]
  rfl

end Silmaril.Proofs.SSA.ControlFlow.Examples
