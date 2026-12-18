module

import Mathlib.Data.Finset.Lattice.Basic

/-! Silmaril checks of the native operations used by Neel Krishnaswami's
SSA records. Source mode substitutes the explicit 4.34 operator and instance
in each left side. Both compilers must reduce to the same right side. -/

namespace SplitTransitions

universe u

theorem finiteUnion {α : Type u} (d : DecidableEq α) (s t : Finset α) :
    @Max.max (Finset α) (@Finset.instMax α d) s t =
      Finset.mk (@Multiset.ndunion α d s.val t.val)
        (@Multiset.Nodup.ndunion α d s.val t.val t.nodup) := rfl

theorem finiteInter {α : Type u} (d : DecidableEq α) (s t : Finset α) :
    @Min.min (Finset α) (@Finset.instMin α d) s t =
      Finset.mk (@Multiset.ndinter α d s.val t.val)
        (@Multiset.Nodup.ndinter α d s.val t.val s.nodup) := rfl

theorem setUnion {α : Type u} (s t : Set α) :
    @Max.max (Set α) (@Set.instMax α) s t = {a | a ∈ s ∨ a ∈ t} := rfl

theorem setInter {α : Type u} (s t : Set α) :
    @Min.min (Set α) (@Set.instMin α) s t = {a | a ∈ s ∧ a ∈ t} := rfl

end SplitTransitions
