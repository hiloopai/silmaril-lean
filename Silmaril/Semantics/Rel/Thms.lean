module
public import Silmaril.Semantics.Rel.Defs
@[expose] public section
namespace Silmaril
universe u v w
namespace Rel
variable {α : Type u} {β : Type v} {γ : Type w}
theorem leftTotal_id' : LeftTotal (id : Rel α α) := leftTotal_id
theorem leftTotal_comp' {R : Rel α β} {S : Rel β γ}
    (hR : LeftTotal R) (hS : LeftTotal S) : LeftTotal (R ○ S) := leftTotal_comp hR hS
theorem leftTotal_iff_dom_eq_univ' {R : Rel α β} :
    LeftTotal R ↔ (toSetRel R).dom = Set.univ := leftTotal_iff_dom_eq_univ
end Rel
namespace UndefRel
variable {α : Type u} {β : Type v} {γ : Type w}
theorem undef_absorbs_left (S : UndefRel β γ) :
    comp (α := α) (β := β) undef S = (undef : UndefRel α γ) := rfl
theorem undef_absorbs_right (R : UndefRel α β) :
    comp (γ := γ) R undef = (undef : UndefRel α γ) := by cases R <;> rfl
end UndefRel
namespace TotalUndefRel
variable {α : Type u} {β : Type v} {γ : Type w}
theorem undef_absorbs_left (S : TotalUndefRel β γ) :
    comp (α := α) (β := β) undef S = (undef : TotalUndefRel α γ) := rfl
theorem undef_absorbs_right (R : TotalUndefRel α β) :
    comp (γ := γ) R undef = (undef : TotalUndefRel α γ) := by cases R <;> rfl
theorem toUndef_comp' (R : TotalUndefRel α β) (S : TotalUndefRel β γ) :
    toUndef (comp R S) = UndefRel.comp (toUndef R) (toUndef S) := toUndef_comp R S
end TotalUndefRel
end Silmaril

@[expose] public section
namespace Silmaril
universe u v
namespace Rel
variable {α : Type u} {β : Type v}
theorem empty_not_leftTotal [Nonempty α] : ¬ LeftTotal (empty : Rel α β) := by
  rintro h
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨b, hb⟩ := h a
  exact hb

theorem empty_id_not_globallyNonempty : ¬ GloballyNonempty (id : Rel Empty Empty) := by
  rintro ⟨a, _, _⟩
  exact nomatch a

theorem globallyNonempty_comp_counterexample :
    GloballyNonempty ({p : PUnit × Bool | p.2 = true} : Rel PUnit Bool) ∧
      GloballyNonempty ({p : Bool × PUnit | p.1 = false} : Rel Bool PUnit) ∧
      ¬ GloballyNonempty
        (comp ({p : PUnit × Bool | p.2 = true} : Rel PUnit Bool)
          ({p : Bool × PUnit | p.1 = false} : Rel Bool PUnit)) := by
  refine ⟨⟨PUnit.unit, true, rfl⟩, ⟨false, PUnit.unit, rfl⟩, ?_⟩
  rintro ⟨a, c, ⟨b, hb, hb'⟩⟩
  cases b <;> simp_all
end Rel

namespace UndefRel
variable {α : Type u} {β : Type v}
theorem undef_not_embed : ¬ ∃ R : Rel α β, embed R = (undef : UndefRel α β) := by
  rintro ⟨R, h⟩
  cases h
end UndefRel

namespace LeftTotalRelCat
variable {α : Type u} {β : Type v}
theorem toUndef_commutes (R : LeftTotalRel α β) :
    TotalUndefRel.toUndef ((toTotalUndefFunctor.map R)) =
      UndefRel.embed (toRelFunctor.map R) := rfl
end LeftTotalRelCat
end Silmaril
