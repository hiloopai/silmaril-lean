module

public import Silmaril.Logic.Isabelle.Logics.Computational.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.Computational.Substitution

/-! # Object-level equality reasoning in first-order rule extensions -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.Computational

open Institution.Examples

variable {k m : ℕ} {S : Type} [Countable S]

theorem sub_shift (t u : FOL.Term k) : t.shift.subst (Fin.cases u UFOL.Term.var) = t :=
  Proofs.Logic.Isabelle.Logics.Computational.sub_shift t u

theorem shift_eq_sub (t : FOL.Term k) : t.shift = t.subst (fun i => .var i.succ) := by
  induction t with
  | var => rfl
  | app s _ h => exact congrArg (UFOL.Term.app s) (funext h)

theorem sub_con (s : S) (σ : Fin k → FOL.Term m) : (con s).subst σ = con s :=
  Proofs.Logic.Isabelle.Logics.Computational.sub_con s σ

theorem sub_unary (s : S) (x : FOL.Term k) (σ : Fin k → FOL.Term m) :
    (unary s x).subst σ = unary s (x.subst σ) := rfl

theorem sub_binary (s : S) (x y : FOL.Term k) (σ : Fin k → FOL.Term m) :
    (binary s x y).subst σ = binary s (x.subst σ) (y.subst σ) :=
  Proofs.Logic.Isabelle.Logics.Computational.sub_binary s x y σ

theorem sub_rel (s : S) (x y : FOL.Term k) (σ : Fin k → FOL.Term m) :
    (rel s x y).subst σ = rel s (x.subst σ) (y.subst σ) :=
  Proofs.Logic.Isabelle.Logics.Computational.sub_rel s x y σ

/-- Local hypotheses in one sequent. There are no external tree assumptions. -/
abbrev Deduces (E : Rules) (Γ : List (FOL.Formula k)) (P : FOL.Formula k) :=
  (extend E).derives [] ⟨k, Γ, P⟩

namespace Deduces

variable {E : Rules} {Γ Δ : List (FOL.Formula k)} {P Q : FOL.Formula k}
variable {x y z u v : FOL.Term k}

theorem hyp (h : P ∈ Γ) : Deduces E Γ P := infer (.fol (.hyp h)) (by simp)

theorem weaken (h : Γ ⊆ Δ) (d : Deduces E Γ P) : Deduces E Δ P :=
  infer (.fol (.weaken h)) (by simpa using d)

theorem mp (d : Deduces E Γ (.imp P Q)) (h : Deduces E Γ P) : Deduces E Γ Q :=
  infer (.fol (.mp (P := P))) (by simpa using And.intro d h)

theorem impI (d : Deduces E (P :: Γ) Q) : Deduces E Γ (.imp P Q) :=
  infer (.fol .impI) (by simpa using d)

theorem left (d : Deduces E Γ (.conj P Q)) : Deduces E Γ P :=
  infer (.fol (.conjunct1 (Q := Q))) (by simpa using d)

theorem right (d : Deduces E Γ (.conj P Q)) : Deduces E Γ Q :=
  infer (.fol (.conjunct2 (P := P))) (by simpa using d)

theorem conj (d : Deduces E Γ P) (h : Deduces E Γ Q) : Deduces E Γ (.conj P Q) :=
  infer (.fol .conjI) (by simpa using And.intro d h)

theorem disjI1 (d : Deduces E Γ P) : Deduces E Γ (.disj P Q) :=
  infer (.fol .disjI1) (by simpa using d)

theorem disjI2 (d : Deduces E Γ Q) : Deduces E Γ (.disj P Q) :=
  infer (.fol .disjI2) (by simpa using d)

theorem disjE {R} (d : Deduces E Γ (.disj P Q)) (l : Deduces E (P :: Γ) R)
    (r : Deduces E (Q :: Γ) R) : Deduces E Γ R :=
  infer (.fol (.disjE (P := P) (Q := Q))) (by simpa using And.intro d (And.intro l r))

theorem falseE (d : Deduces E Γ .bot) : Deduces E Γ P :=
  infer (.fol .falseE) (by simpa using d)

theorem allI {P : FOL.Formula (k + 1)} (d : Deduces E (Γ.map FOL.Formula.shift) P) :
    Deduces E Γ (.all P) := infer (.fol .allI) (by simpa using d)

theorem refl (x : FOL.Term k) : Deduces E Γ (.eq x x) := infer (.fol .refl) (by simp)

/-- Substitution into an object formula represented with one extra variable. -/
theorem replace (F : FOL.Formula (k + 1)) (f : FOL.Term k → FOL.Formula k)
    (inst : ∀ t, F.inst t = f t) (d : Deduces E Γ (.eq x y)) (h : Deduces E Γ (f x)) :
    Deduces E Γ (f y) := by
  rw [← inst y]
  exact infer (.fol (.subst (a := x) F)) (by simpa [inst] using And.intro d h)

theorem symm (d : Deduces E Γ (.eq x y)) : Deduces E Γ (.eq y x) :=
  replace (.eq (.var 0) x.shift) (fun t => .eq t x)
    (by simp [FOL.Formula.inst, FOL.Formula.subst, UFOL.Term.subst, sub_shift]) d (refl x)

theorem trans (d : Deduces E Γ (.eq x y)) (h : Deduces E Γ (.eq y z)) : Deduces E Γ (.eq x z) :=
  replace (.eq x.shift (.var 0)) (.eq x)
    (by simp [FOL.Formula.inst, FOL.Formula.subst, UFOL.Term.subst, sub_shift]) h d

theorem cong (F : FOL.Term (k + 1)) (f : FOL.Term k → FOL.Term k)
    (inst : ∀ t, F.subst (Fin.cases t UFOL.Term.var) = f t) (d : Deduces E Γ (.eq x y)) :
    Deduces E Γ (.eq (f x) (f y)) :=
  replace (.eq (f x).shift F) (fun t => .eq (f x) (f t))
    (by simp [FOL.Formula.inst, FOL.Formula.subst, sub_shift, inst]) d (refl _)

theorem unary_cong (s : S) (d : Deduces E Γ (.eq x y)) :
    Deduces E Γ (.eq (unary s x) (unary s y)) :=
  cong (unary s (.var 0)) (unary s) (by simp [sub_unary, UFOL.Term.subst]) d

theorem binary_left (s : S) (z : FOL.Term k) (d : Deduces E Γ (.eq x y)) :
    Deduces E Γ (.eq (binary s x z) (binary s y z)) :=
  cong (binary s (.var 0) z.shift) (fun t => binary s t z)
    (by simp [sub_binary, UFOL.Term.subst, sub_shift]) d

theorem binary_right (s : S) (z : FOL.Term k) (d : Deduces E Γ (.eq x y)) :
    Deduces E Γ (.eq (binary s z x) (binary s z y)) :=
  cong (binary s z.shift (.var 0)) (binary s z)
    (by simp [sub_binary, UFOL.Term.subst, sub_shift]) d

theorem binary_cong (s : S) (d : Deduces E Γ (.eq x y)) (e : Deduces E Γ (.eq u v)) :
    Deduces E Γ (.eq (binary s x u) (binary s y v)) :=
  trans (binary_left s u d) (binary_right s y e)

theorem rel_left (s : S) (z : FOL.Term k) (d : Deduces E Γ (.eq x y)) (h : Deduces E Γ (rel s x z)) :
    Deduces E Γ (rel s y z) :=
  replace (rel s (.var 0) z.shift) (fun t => rel s t z)
    (by simp [FOL.Formula.inst, sub_rel, UFOL.Term.subst, sub_shift]) d h

theorem rel_right (s : S) (z : FOL.Term k) (d : Deduces E Γ (.eq x y)) (h : Deduces E Γ (rel s z x)) :
    Deduces E Γ (rel s z y) :=
  replace (rel s z.shift (.var 0)) (rel s z)
    (by simp [FOL.Formula.inst, sub_rel, UFOL.Term.subst, sub_shift]) d h

theorem relation (s : S) (d : Deduces E Γ (.eq x y)) (e : Deduces E Γ (.eq u v))
    (h : Deduces E Γ (rel s x u)) : Deduces E Γ (rel s y v) :=
  rel_right s y e (rel_left s u d h)

end Deduces
end Silmaril.Logic.Isabelle.Logics.Computational
