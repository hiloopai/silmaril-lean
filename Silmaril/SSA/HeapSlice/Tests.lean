module

import Silmaril.SSA.HeapSlice.Thms
import Silmaril.SSA.HeapSlice.Separation.Thms
import Silmaril.SSA.HeapSlice.Convolution
import Silmaril.SSA.HeapSlice.ValueHeap.Thms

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

-- Any two fully hidden names represent the same class.
example (n m : Nat) : Res.mk {n} n = Res.mk {m} m := by
  apply (normalized_eq_iff (by simp [supp_name]) (by simp [supp_name])).mpr
  refine ⟨FinPerm.swap n m, ?_, by simp, by simp [supp_name]⟩
  change FinPerm.swap n m n = m
  simp

example (o p : Res Nat (Heap Nat)) (avoid : Finset Nat) :
    ∃ s h t g, o = Res.mk s h ∧ p = Res.mk t g ∧ Disjoint s t := by
  obtain ⟨s, h, t, g, hs, ht, _, sub, disj, _⟩ := apart o p avoid
  exact ⟨s, h, t, g, hs, ht, disj.mono_right (sub.trans Finset.subset_union_right)⟩

-- The cartesian and separating structures coexist.
example : Limits.HasFiniteLimits (Obj Nat) := inferInstance
example : HasSubobjectClassifier (Obj Nat) := inferInstance
example : Limits.HasImages (Obj Nat) := inferInstance
example : @MonoidalClosed (Obj Nat) _ (cartesian Nat (Heap Nat)).toMonoidalCategory :=
  cartesianClosed Nat (Heap Nat)

private abbrev R := separation Nat (Heap Nat)

example (X Y : Obj Nat) :
    wand X Y ≅ BaseChange.prod R.left
      (exponential (BaseChange.pull R.right X) (BaseChange.pull R.merge Y)) :=
  R.wandIso X Y

-- Points-to predicates are transported by renaming. Separate locations may
-- hold the same name, even when one of the locations is that name.
private def cell : Assertion Nat (Heap Nat) := Predicate.range (footprint (pts Nat))

example : R.star cell cell (Heap.union (Heap.single 0 (.name 0)) (Heap.single 1 (.name 0))) :=
  (heapStar_iff ..).mpr ⟨Heap.single 0 (.name 0), Heap.single 1 (.name 0),
    ⟨(0, .name 0), rfl⟩, ⟨(1, .name 0), rfl⟩, by simp, rfl⟩

example : ¬cell Heap.empty := by
  rintro ⟨⟨l, v⟩, e⟩
  have h : (Heap.single l v).dom = ∅ := congrArg Heap.dom e
  simp at h

example : ¬∃ m : Spec.allNames.sub ⟶ Spec.allNames.sub, ∀ x, (m x).val.1 = 0 :=
  Spec.constant_name_counterexample.2

-- A single value can contain several names.
private abbrev Links := ValueHeap Nat (Nat × Nat)

noncomputable example : MonoidalClosed (Family Nat Links) := inferInstance

example (a b c : Nat) :
    supp (𝔸 := Nat) (ValueHeap.single a (b, c)) = {a} ∪ ({b} ∪ {c}) := by
  rw [ValueHeap.supp_single, supp_prod, supp_name, supp_name]

example : NomSepAlg.W1 Nat Links := ValueHeap.w1

noncomputable example : (ValueHeap.pinnedFamilies Nat).functor.Braided := inferInstance

example (X Y : Family Nat (ValueHeap Nat (Val Nat))) :
    (ValueHeap.pinnedFamilies Nat).functor.obj (wand X Y) ≅
      wand ((ValueHeap.pinnedFamilies Nat).functor.obj X)
        ((ValueHeap.pinnedFamilies Nat).functor.obj Y) :=
  ValueHeap.pinnedWand X Y

end Silmaril.SSA.HeapSlice
