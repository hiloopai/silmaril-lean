module

public import Silmaril.Logic.Smt.Uflia.Same.Defs

public section

namespace Silmaril.Logic.Smt.Uflia.Proofs

variable {U : Type} {A : Signature U}

theorem allFin_eq_true : ∀ {n : Nat} {f : Fin n → Bool}, allFin n f = true → ∀ k, f k = true
  | 0, _, _, k => k.elim0
  | n + 1, f, h, k => by
    simp only [allFin, Bool.and_eq_true] at h
    cases k using Fin.cases with
    | zero => exact h.1
    | succ k => exact allFin_eq_true (f := fun k => f k.succ) h.2 k

variable [DecidableEq U]

theorem operation_same_sound {sym : SymbolTest A} {n inputs output n' inputs' output'}
    {op : Operation A n inputs output} {op' : Operation A n' inputs' output'}
    (h : Operation.same sym op op' = true) :
    n = n' ∧ inputs ≍ inputs' ∧ output = output' ∧ op ≍ op' := by
  cases op <;> cases op' <;> simp only [Operation.same, beq_iff_eq, reduceCtorEq] at h
  case uf.uf f g =>
    obtain ⟨rfl, hi, rfl, hf⟩ := sym.sound h
    cases hi; cases hf; exact ⟨rfl, .rfl, rfl, .rfl⟩
  all_goals (try subst h); exact ⟨rfl, .rfl, rfl, .rfl⟩

theorem term_same_sound {sym : SymbolTest A} {s : SortCode U} (p : Term A s) :
    ∀ {t : SortCode U} {q : Term A t}, Term.same sym p q = true → s = t ∧ p ≍ q := by
  induction p with
  | var i => exact i.elim0
  | app op args ih =>
    intro t q h
    cases q with
    | var j => exact j.elim0
    | app op' args' =>
      simp only [Term.same, Bool.and_eq_true] at h
      obtain ⟨hop, hargs⟩ := h
      obtain ⟨rfl, hi, rfl, hop⟩ := operation_same_sound hop
      cases hi; cases hop
      simp only [dite_true] at hargs
      have hall := allFin_eq_true hargs
      have : args = args' := funext fun k => eq_of_heq (ih k (hall k)).2
      subst this
      exact ⟨rfl, .rfl⟩

end Silmaril.Logic.Smt.Uflia.Proofs
