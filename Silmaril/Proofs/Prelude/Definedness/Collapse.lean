module

public import Silmaril.Prelude.Definedness.Collapse.Defs
import Silmaril.Prelude.Definedness.Split.Thms

/-! Proofs for `Silmaril.Prelude.Definedness.Collapse.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.Definedness.Collapse

open Silmaril Silmaril.Collapse

universe u

variable {α : Type u} [HasDefinedness α]

theorem mk_eq_mk_iff {x y : α} : mk x = mk y ↔ CollapseRel x y := Quotient.eq

theorem mk_injective_iff :
    Function.Injective (mk : α → Collapse α) ↔ Subsingleton (UndefinedValues α) := by
  rw [subsingleton_undefinedValues_iff]
  constructor
  · intro h a b ha hb
    exact h (Quotient.sound (Or.inr ⟨ha, hb⟩))
  · intro h a b hab
    rcases mk_eq_mk_iff.1 hab with e | ⟨ha, hb⟩
    · exact e
    · exact h a b ha hb

/-- A reflexive relation is the collapse iff it relates the undefined values, separates the
defined ones and crosses no strata. -/
theorem forall_iff_collapseRel_iff {r : α → α → Prop} (hr : ∀ x, r x x) :
    (∀ x y, r x y ↔ CollapseRel x y) ↔
      UndefinedRelated r ∧ SeparatesDefined r ∧ NoCrossStratum r := by
  constructor
  · intro h
    refine ⟨fun x y hx hy => (h x y).2 (Or.inr ⟨hx, hy⟩), fun x y hx _ hxy => ?_, ?_⟩
    · rcases (h x y).1 hxy with e | ⟨hx', _⟩
      · exact e
      · exact absurd hx hx'
    · intro x y hx hy
      refine ⟨fun hxy => ?_, fun hyx => ?_⟩
      · rcases (h x y).1 hxy with e | ⟨hx', _⟩
        · exact hy (e ▸ hx)
        · exact hx' hx
      · rcases (h y x).1 hyx with e | ⟨_, hx'⟩
        · exact hy (e ▸ hx)
        · exact hx' hx
  · rintro ⟨hU, hS, hC⟩ x y
    refine ⟨fun hxy => ?_, fun hxy => ?_⟩
    · by_cases hx : IsDefined x
      · by_cases hy : IsDefined y
        · exact Or.inl (hS x y hx hy hxy)
        · exact absurd hxy (hC x y hx hy).1
      · by_cases hy : IsDefined y
        · exact absurd hxy (hC y x hy hx).2
        · exact Or.inr ⟨hx, hy⟩
    · rcases hxy with e | ⟨hx, hy⟩
      · exact e ▸ hr x
      · exact hU x y hx hy

theorem toQuotient_injective_iff (s : Setoid α) (h : UndefinedRelated s.r) :
    Function.Injective (toQuotient s h) ↔ SeparatesDefined s.r ∧ NoCrossStratum s.r := by
  have key : Function.Injective (toQuotient s h) ↔ ∀ x y, s.r x y ↔ CollapseRel x y := by
    constructor
    · intro hi x y
      refine ⟨fun hxy => mk_eq_mk_iff.1 (hi (Quotient.sound hxy)), fun hxy => ?_⟩
      rcases hxy with e | ⟨hx, hy⟩
      · exact e ▸ s.iseqv.refl x
      · exact h x y hx hy
    · intro hiff p q hpq
      induction p using ind with | h x => ?_
      induction q using ind with | h y => ?_
      exact mk_eq_mk_iff.2 ((hiff x y).1 (Quotient.exact hpq))
  rw [key, forall_iff_collapseRel_iff s.iseqv.refl]
  exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

end Silmaril.Proofs.Prelude.Definedness.Collapse
