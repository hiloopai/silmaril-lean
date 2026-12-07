module

public import Silmaril.Logic.SetTheory.Trace.Defs

@[expose] public section

namespace Silmaril.Logic.SetTheory.Inductive.Trace.Proofs
open Silmaril.Logic.SetTheory.Inductive.Trace

universe u

open Formula

variable {M : Type u} [Membership M M]

theorem eval_shiftState {n : Nat} (p : Formula (n + 1)) (E : Fin n → M) (a b : M) :
    (shiftState p).eval (Fin.cons b (Fin.cons a E)) ↔ p.eval (Fin.cons b E) := by
  rw [shiftState, eval_subst, cons_comp_lift]
  rfl

theorem eval_reach {n : Nat} (R : Formula (n + 2)) (F : Formula (n + 1)) (E : Fin n → M)
    (k : Nat) (x : M) :
    (reach R F k).eval (Fin.cons x E) ↔ Run (Step R E) (Holds F E) k x := by
  induction k generalizing x with
  | zero =>
    refine ⟨fun h => ⟨fun _ => x, rfl, fun _ h => absurd h (Nat.not_lt_zero _), h⟩, ?_⟩
    rintro ⟨t, h0, -, hF⟩
    exact h0 ▸ hF
  | succ k ih =>
    simp only [reach, eval, eval_shiftState, ih]
    constructor
    · rintro ⟨y, hR, t, h0, hs, hF⟩
      refine ⟨fun i => Nat.casesOn i x t, rfl, ?_, hF⟩
      intro i hi
      cases i with
      | zero =>
        show Step R E x (t 0)
        rw [h0]
        exact hR
      | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨t, h0, hs, hF⟩
      refine ⟨t 1, h0 ▸ hs 0 (Nat.succ_pos _), fun i => t (i + 1), rfl, ?_, hF⟩
      intro i hi
      exact hs (i + 1) (Nat.succ_lt_succ hi)

theorem holds_sentence (I : Formula 1) (R : Formula 2) (F : Formula 1) (k : Nat) :
    Formula.holds (M := M) (sentence I R F k) ↔
      ∃ x : M, Holds I Fin.elim0 x ∧ Run (Step R Fin.elim0) (Holds F Fin.elim0) k x := by
  simp only [sentence, holds, eval, eval_reach]
  rfl

end Silmaril.Logic.SetTheory.Inductive.Trace.Proofs

namespace Silmaril.Logic.SetTheory.Inductive.Trace.Proofs
open Silmaril.Logic.SetTheory.Inductive.Trace

universe v

open Formula

theorem holds_isEmpty {n : Nat} (E : Fin n → ZFSet.{v}) (x : ZFSet.{v}) :
    Holds (isEmpty (n := n)) E x ↔ x = ∅ := by
  show (∀ a, ¬ a ∈ x) ↔ _
  refine ⟨fun h => ZFSet.eq_empty x |>.2 fun a => h a, ?_⟩
  rintro rfl a
  exact ZFSet.notMem_empty a

theorem step_isSucc {n : Nat} (E : Fin n → ZFSet.{v}) (x y : ZFSet.{v}) :
    Step (isSucc (n := n)) E x y ↔ y = SetTheory.succ x := by
  show (∀ z, z ∈ y ↔ z ∈ x ∨ z = x) ↔ _
  refine ⟨fun h => ZFSet.ext fun z => ?_, ?_⟩
  · rw [h z, SetTheory.mem_succ, or_comm]
  · rintro rfl z
    rw [SetTheory.mem_succ, or_comm]

/-- Successor runs from `∅` are exactly the von Neumann numerals. -/
theorem run_succ_iff {n : Nat} (E : Fin n → ZFSet.{v}) (P : ZFSet.{v} → Prop) (k : Nat) :
    Run (Step (isSucc (n := n)) E) P k ∅ ↔ P (SetTheory.numeral k) := by
  constructor
  · rintro ⟨t, h0, hs, hP⟩
    have ht : ∀ i ≤ k, t i = SetTheory.numeral i := by
      intro i hi
      induction i with
      | zero => exact h0
      | succ i ih =>
        rw [(step_isSucc E _ _).1 (hs i hi), ih (Nat.le_of_succ_le hi)]
        rfl
    exact ht k le_rfl ▸ hP
  · intro hP
    exact ⟨SetTheory.numeral, rfl, fun i _ => (step_isSucc E _ _).2 rfl, hP⟩

theorem holds_succSentence (F : Formula 1) (k : Nat) :
    Formula.holds (M := ZFSet.{v}) (succSentence F k) ↔ Holds F Fin.elim0 (SetTheory.numeral.{v} k) := by
  rw [succSentence, holds_sentence]
  constructor
  · rintro ⟨x, hx, hrun⟩
    rw [(holds_isEmpty _ x).1 hx] at hrun
    exact (run_succ_iff _ _ k).1 hrun
  · intro h
    exact ⟨∅, (holds_isEmpty _ _).2 rfl, (run_succ_iff _ _ k).2 h⟩

end Silmaril.Logic.SetTheory.Inductive.Trace.Proofs
