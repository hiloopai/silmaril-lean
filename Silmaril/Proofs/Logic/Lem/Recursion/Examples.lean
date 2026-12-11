module

public import Silmaril.Logic.Lem.Recursion.Examples.Defs
public import Mathlib.Computability.Ackermann

public section

namespace Silmaril.Logic.Lem.Recursion.Examples.Proofs

open Core

attribute [local instance] TypeModel.unit

theorem parity_solves (δ : TyEnv 0) : parity.Solves Data.model (parityImpl δ) := by
  funext ⟨i, n⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · cases n with
    | zero => rfl
    | succ n =>
      change n.bodd = !n.succ.bodd
      simp [Nat.bodd_succ]
  · cases n with
    | zero => rfl
    | succ n => exact (Nat.bodd_succ n).symm

open Suffix in
theorem suffix_solves (δ : TyEnv 1) : group.Solves builtinModel (impl δ) := by
  funext ⟨i, xs⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals cases xs <;> rfl

open Ackermann in
theorem ack_decreases (δ : TyEnv 0) : group.Decreases model (order δ).rel := by
  rintro ⟨i, m, n⟩
  cases m with
  | zero => exact True.intro
  | succ m =>
    cases n with
    | zero => exact ⟨Prod.Lex.left _ _ (Nat.lt_succ_self m), fun _ => True.intro⟩
    | succ n =>
      exact ⟨Prod.Lex.right _ (Nat.lt_succ_self n),
        fun _ => ⟨Prod.Lex.left _ _ (Nat.lt_succ_self m), fun _ => True.intro⟩⟩

open Ackermann in
theorem ack_solves (δ : TyEnv 0) :
    group.Solves model (fun x : Key sig δ => ack x.2.1 x.2.2) := by
  funext ⟨i, m, n⟩
  cases m with
  | zero => exact (ack_zero n).symm
  | succ m =>
    cases n with
    | zero => exact (ack_succ_zero m).symm
    | succ n => exact (ack_succ_succ m n).symm

theorem loop_none (grow : Bool) (δ : TyEnv 0) (n depth : Nat) :
    (loop grow).eval Data.model δ depth ⟨0, n.succ⟩ = none := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    cases grow
    · change ((loop false).eval Data.model δ depth ⟨0, n.succ⟩).bind some = none
      rw [ih]; rfl
    · change ((loop true).eval Data.model δ depth ⟨0, n.succ⟩).bind (fun v => some (Nat.succ v)) = none
      rw [ih]; rfl

theorem loop_impossible (N : Model (Data.fragment.sum loopSig.fragment))
    (old : N.reduct Hom.left = Data.model) : ¬ (loop true).Valid N := by
  intro valid
  have e := ((loop true).valid_iff N).mp valid Fin.elim0
  rw [old] at e
  exact Nat.succ_ne_self _ (congrFun e ⟨0, Nat.succ 0⟩)

end Silmaril.Logic.Lem.Recursion.Examples.Proofs
