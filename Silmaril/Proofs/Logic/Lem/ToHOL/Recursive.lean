module

public import Silmaril.Logic.Lem.ToHOL.Recursive.Defs

public section

namespace Silmaril.Logic.Lem.ToHOL.Recursive.Proofs

open Core Recursion

variable {n k : Nat} {F : Fragment} {S : Signature n k} (g : Group F S)

theorem equations_iff {I : TypeModel} (N : Model (F.sum S.fragment)) :
    (∀ e ∈ equations g, family.holds ⟨I, N.sum builtinModel⟩ e) ↔ g.Valid N := by
  rw [g.valid_iff]
  constructor
  · intro hs δ
    funext ⟨i, x⟩
    let fr := (g.rules i).select δ x
    have hc := (g.rules i).select_mem δ x
    have eq := (equation_holds_iff _ _ _).mp (hs _ ⟨i, fr.toClause, hc, rfl⟩) δ fr.env
    rw [← (g.rules i).pattern_select δ x]
    exact (g.core_equation_iff N δ i _ hc fr.env).mp eq
  · rintro h _ ⟨i, c, hc, rfl⟩
    exact (equation_holds_iff _ _ _).mpr fun δ ξ =>
      (g.core_equation_iff N δ i c hc ξ).mpr (congrFun (h δ) _)

theorem entails_iff_of_expansion (ps : Set (Sentence F)) (q : Sentence F)
    (expand : ∀ M : Interpretation F, (∀ p ∈ ps, p.holds M) →
      ∃ E : Interpretation (F.sum S.fragment), E.reduct Hom.left = M ∧ g.Valid E.terms) :
    (Core.plain.room F).Entails ps q ↔
      (family.plain.room (target F S)).Entails (equations g ∪ old S '' ps) (old S q) := by
  constructor
  · intro h N hp
    exact (holds_old N q).mpr (h _ fun p hm =>
      (holds_old N p).mp (hp _ (Or.inr ⟨p, hm, rfl⟩)))
  · intro h M hp
    obtain ⟨E, rfl, valid⟩ := expand M hp
    let _ := E.types
    let N : Interpretation (target F S) := ⟨E.types, E.terms.sum builtinModel⟩
    apply (holds_old N q).mp
    apply h N
    rintro e (he | ⟨p, hm, rfl⟩)
    · exact (equations_iff g E.terms).mpr valid e he
    · exact (holds_old N p).mpr (hp p hm)

end Silmaril.Logic.Lem.ToHOL.Recursive.Proofs
