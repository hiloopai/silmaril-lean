module

public import Silmaril.Logic.Isabelle.Logics.ZF.Expansion.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Expansion

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.ZF
open FOL (Term Formula eval holds)

variable {M : Type*} [Membership M M] (A : Algebra M) {k l : ℕ}

theorem symbol_injective : Function.Injective (@symbol k) := by
  intro P Q h
  exact Formula.code_injective (Nat.pair_eq_pair.mp (Nat.add_right_cancel h)).2

theorem bound_lt_symbol (P : Formula k) : bound P < symbol P := by
  exact lt_of_le_of_lt (Nat.left_le_pair _ _) (Nat.lt_add_of_pos_right (by decide))

private theorem stage_eq {o n : ℕ} (h : o < n) : stage A n o = operations A o := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : o = n
    · subst o; simp [stage, operations]
    · simp [stage, he, ih (by omega)]

private theorem eval_stage (n : ℕ) (η : Fin k → M) (t : Term k) (h : termBound t < n) :
    eval (interpret A (stage A n)) η t = eval (model A) η t := by
  induction t with
  | var => rfl
  | app o ts ih =>
    simp only [termBound, max_lt_iff] at h
    have he := funext (fun i => ih i ((Finset.le_sup (f := fun j => termBound (ts j))
      (Finset.mem_univ i)).trans_lt h.2))
    simp only [eval, he, stage_eq A h.1]

private theorem holds_stage (n : ℕ) (η : Fin k → M) (P : Formula k) (h : bound P < n) :
    holds (interpret A (stage A n)) η P ↔ holds (model A) η P := by
  induction P <;> simp only [bound, max_lt_iff] at h
  case eq => simp only [holds, eval_stage A n η _ h.1, eval_stage A n η _ h.2]
  case rel r ts =>
    have he := funext (fun i => eval_stage A n η (ts i)
      ((Finset.le_sup (f := fun j => termBound (ts j)) (Finset.mem_univ i)).trans_lt h))
    simp only [holds, he]
  case bot => rfl
  case conj _ _ hi hj => exact and_congr (hi η h.1) (hj η h.2)
  case disj _ _ hi hj => exact or_congr (hi η h.1) (hj η h.2)
  case imp _ _ hi hj => exact imp_congr (hi η h.1) (hj η h.2)
  case all _ ih => exact forall_congr' (fun x => ih (Fin.cons x η) h)
  case ex _ ih => exact exists_congr (fun x => ih (Fin.cons x η) h)

private theorem image_eq (P : Formula (l + 2)) (xs : Fin (l + 1) → M) :
    operations A (symbol P) (l + 1) xs = A.image (xs 0)
      (fun x y => holds (model A) (Fin.cons y (Fin.cons x (Fin.tail xs))) P) := by
  have hp : ∃ Q : Formula (l + 2), symbol Q = symbol P := ⟨P, rfl⟩
  have h2 : symbol P ≠ 2 := by unfold symbol; omega
  have h3 : symbol P ≠ 3 := by unfold symbol; omega
  simp only [operations, install, h2, h3, ite_false, dite_eq_left hp, symbol_injective hp.choose_spec]
  apply congrArg (A.image (xs 0))
  funext x y
  exact propext (holds_stage A _ _ P (bound_lt_symbol P))

theorem eval_primReplace (η : Fin k → M) (a : Term k) (P : Formula (l + 2))
    (σ : Fin l → Term k) :
    eval (model A) η (primReplace a P σ) = A.image (eval (model A) η a)
      (fun x y => holds (model A) (Fin.cons y (Fin.cons x (fun i => eval (model A) η (σ i)))) P) := by
  exact image_eq A P (fun i => eval (model A) η ((Fin.cons a σ : Fin (l + 1) → Term k) i))

end Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Expansion
