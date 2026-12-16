module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Boundary

/-! # Counterexamples to forgetting requests, shape failures and spelling -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Boundary

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Nested
open Silmaril.SSA.IndexedLambdaSSA.Nested.Boundary
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open LambdaSSA.Semantics (Env)
open Silmaril.Elgot.ITree

private theorem pending (M : Typed.Model Unit Unit sig) (env : Env Unit) (f : Bool) :
    Linked.written M (call f).val env (.finite (fun _ => ()) [] (.call true .unit .pending)) ↔ f = true := by
  simp [Linked.written, Trace.written, Trace.Admits, Trace.finite, Trace.allowed, Offers, call,
    Operations.region, Operations.expr, runs, Silmaril.SSA.IndexedProducts.fold, Outcomes.bind, Outcomes.ret]
  rfl

theorem separated (M : Typed.Model Unit Unit sig) :
    Linked.written M (call true).val ≠ Linked.written M (call false).val := by
  intro eq
  have h := (pending M (fun _ => .unit) true).mpr rfl
  rw [eq] at h
  cases (pending M _ false).mp h

universe u v w
variable {α : Type v} {σ : Type w} {E : Type u → Type u}

theorem same_tree (h : LambdaSSA.Semantics.Interaction.Primitive E Bool α) (env : Env α) :
    (trees h).region env bad = (trees h).region env spin := by
  simp only [bad, spin, Operations.region, Operations.expr, Operations.select,
    Silmaril.SSA.IndexedProducts.fold, trees, pure_bind]
  exact (iterate_pure_loop (E := E)
    (fun _ : Fin 1 × Value α => ((0 : Fin 1), Value.unit)) (0, .unit)).symm

theorem different_divergence (I : Bool → Value α → σ → Value α → σ → Prop)
    (F : Bool → Value α → σ → σ → Prop) (D : Bool → Value α → σ → Prop) (env : Env α) (s : σ) :
    ¬((runs I F D).region env bad).diverges s ∧ ((runs I F D).region env spin).diverges s := by
  simp only [bad, spin, Operations.region, Operations.expr, Operations.select,
    Silmaril.SSA.IndexedProducts.fold, runs, Outcomes.ret_bind]
  refine ⟨id, .inl ⟨fun i => Nat.casesOn i .entry (fun _ => .block 0 .unit s), rfl, ?_⟩⟩
  intro i
  cases i with
  | zero => exact ⟨Nat.zero_lt_succ _, rfl, rfl⟩
  | succ => exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl⟩

theorem raw_noninjective : ¬ Function.Injective (Region.expand (p := .unaryBinary) (Φ := Bool)) := by
  let b : Region .unaryBinary Bool := .br 0 (.var 0)
  intro inj
  have eq : Region.let₁ (.var 0) b = Region.matchSum .unary (.var 0) (fun _ => b) := inj rfl
  cases eq

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Boundary
