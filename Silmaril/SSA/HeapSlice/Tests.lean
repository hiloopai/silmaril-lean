module

import Silmaril.SSA.HeapSlice.Thms

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory MonoidalCategory

-- The instances are available on the heap specialization.
noncomputable example : SymmetricCategory (Obj Nat) := inferInstance
noncomputable example : MonoidalClosed (Obj Nat) := inferInstance
example (X : Obj Nat) : tensorRight X ⊣ internalHom X := adjunction X

-- An argument may mention the same names as the wand. Compatibility
-- checks only the domains of the owned heaps.
private abbrev Names := pure Nat (Heap Nat) Nat
private def keep : Hom (tensor Names Names) Names where
  toFun p := p.fst
  map_smul _ _ := rfl
  map_fp p := SepAlg.join_func (SepAlg.join_emp _) p.join

private def remember (n : Nat) : wand Names Names := curry keep n

example (n : Nat) : applyWand (remember n) n (Finset.disjoint_empty_left _) = n := rfl

example : remember 0 ≠ remember 1 := by
  intro h
  have e := congrArg (fun k : (wand Names Names).carrier =>
    applyWand k (0 : Nat) (Finset.disjoint_empty_right _)) h
  exact Nat.zero_ne_one e

-- The free name of a remembered value is hidden by restriction.
example (n : Nat) : supp (𝔸 := Nat) (Res.mk {n} n) = ∅ := by
  rw [Res.supp_mk, supp_name, Finset.sdiff_self]

example (o p : Res Nat (Heap Nat)) (avoid : Finset Nat) :
    ∃ s h t g, o = Res.mk s h ∧ p = Res.mk t g ∧ Disjoint s t := by
  obtain ⟨s, h, t, g, hs, ht, _, sub, disj, _⟩ := apart o p avoid
  exact ⟨s, h, t, g, hs, ht, disj.mono_right (sub.trans Finset.subset_union_right)⟩

end Silmaril.SSA.HeapSlice
