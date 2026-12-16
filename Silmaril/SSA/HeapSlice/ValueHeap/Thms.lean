module

public import Silmaril.SSA.HeapSlice.ValueHeap.Algebra
public import Silmaril.SSA.HeapSlice.BaseChange
public import Silmaril.SSA.HeapSlice.Parameters
public import Mathlib.CategoryTheory.Adjunction.Unique
import Silmaril.Proofs.SSA.HeapSlice.HeapSupport

/-!
# Support and comparison with Krishnaswami's original heaps

New proofs for §§1.2, 2.1 of *A commutative state monad over heaps*.
The category, tensor and wand apply directly via the separation algebra.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice.ValueHeap

open _root_.SSA _root_.SSA.Nom CategoryTheory

variable {A V : Type} [DecidableEq A] {h g : ValueHeap A V}

theorem union_some (d : Disjoint h.dom g.dom) (a : A) (v : V) :
    (union h g).val a = some v ↔ h.val a = some v ∨ g.val a = some v :=
  Proofs.union_some d a v

theorem names_union (d : Disjoint h.dom g.dom) (s : V → Finset A) :
    (union h g).names s = h.names s ∪ g.names s :=
  Proofs.names_union d s

variable [Nominal A V]

/-- The points-to family, allowing values with arbitrary finite support. -/
@[implicit_reducible] def points (A V : Type) [DecidableEq A] [Nominal A V] :
    Family A (ValueHeap A V) where
  carrier := A × V
  fp p := single p.1 p.2
  fp_smul π p := (smul_single π p.1 p.2).symm

section Support

variable [Infinite A]

theorem dom_subset_supp (h : ValueHeap A V) : h.dom ⊆ supp (𝔸 := A) h :=
  Proofs.keys h

theorem supp_val_subset {a : A} {v : V} (k : h.val a = some v) :
    supp (𝔸 := A) v ⊆ supp h :=
  Proofs.stored k

/-- The domain and the supports of the stored values give the least support. -/
theorem supp_eq (h : ValueHeap A V) : supp (𝔸 := A) h = h.names supp :=
  Proofs.heap_support h

theorem supp_single (a : A) (v : V) :
    supp (𝔸 := A) (single a v) = {a} ∪ supp v := by
  rw [supp_eq]; simp [names, single]

theorem w1 : NomSepAlg.W1 A (ValueHeap A V) := by
  rintro h g _ ⟨d, rfl⟩
  rw [supp_eq, supp_eq, supp_eq, names_union d]

end Support

section Comparison

variable (h g w : ValueHeap A (Val A))

omit [DecidableEq A] in
@[simp] theorem pinned_empty : pinned A empty = Heap.empty := rfl

@[simp] theorem pinned_single (a : A) (v : Val A) :
    pinned A (single a v) = Heap.single a v :=
  Heap.ext_val rfl

@[simp] theorem pinned_union : pinned A (union h g) = Heap.union (pinned A h) (pinned A g) := rfl

theorem pinned_join :
    SepAlg.Join (pinned A h) (pinned A g) (pinned A w) ↔ SepAlg.Join h g w := by
  rw [Heap.join_iff, join_iff, ← pinned_union, (pinned A).injective.eq_iff]; rfl

/-- The specialization is an isomorphism of nominal sets. -/
def pinnedIso (A : Type) [DecidableEq A] :
    nominalSet A (ValueHeap A (Val A)) ≅ nominalSet A (Heap A) where
  hom := ⟨pinned A, fun _ _ => rfl, fun _ => rfl⟩
  inv := ⟨(pinned A).symm, fun _ _ => rfl, fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Postcomposition with the isomorphism in each direction. -/
def pinnedFamilies (A : Type) [DecidableEq A] : Family A (ValueHeap A (Val A)) ≌ Obj A where
  functor := BaseChange.sigma (pinnedIso A).hom
  inverse := BaseChange.sigma (pinnedIso A).inv
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := rfl

def pinnedPoints : (pinnedFamilies A).functor.obj (points A (Val A)) ≅ pts A where
  hom := ⟨id, fun _ _ => rfl, fun p => (pinned_single p.1 p.2).symm⟩
  inv := ⟨id, fun _ _ => rfl, fun p => pinned_single p.1 p.2⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def pinnedUnit : (pinnedFamilies A).functor.obj (unit A (ValueHeap A (Val A))) ≅ unit A (Heap A) :=
  Iso.refl _

variable (X Y : Family A (ValueHeap A (Val A)))

/-- Both tensor presentations retain exactly the same entries. -/
def pinnedTensor : (pinnedFamilies A).functor.obj (tensor X Y) ≅
    tensor ((pinnedFamilies A).functor.obj X) ((pinnedFamilies A).functor.obj Y) where
  hom := ⟨fun p => ⟨p.fst, p.snd, pinned A p.fp, (pinned_join ..).mpr p.join⟩,
    fun _ _ => rfl, fun _ => rfl⟩
  inv := ⟨fun p => ⟨p.fst, p.snd, (pinned A).symm p.fp, (pinned_join ..).mp p.join⟩,
    fun _ _ => rfl, fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The specialization respects the unitors and associator. -/
noncomputable def pinnedCore : (pinnedFamilies A).functor.CoreMonoidal where
  εIso := pinnedUnit.symm
  μIso X Y := (pinnedTensor X Y).symm
  μIso_hom_natural_left _ _ := rfl
  μIso_hom_natural_right _ _ := rfl
  associativity _ _ _ := Hom.ext fun _ => Split.Pair.ext rfl (Split.Pair.ext rfl rfl)
  left_unitality _ := rfl
  right_unitality _ := rfl

/-- Strong symmetric monoidal change of presentation. -/
noncomputable instance pinnedBraided : (pinnedFamilies A).functor.Braided where
  toMonoidal := pinnedCore.toMonoidal
  braided _ _ := rfl

/-- Compare right tensoring before and after changing the base. -/
def pinnedTimes :
    (separation A (Heap A)).times ((pinnedFamilies A).functor.obj X) ⋙ (pinnedFamilies A).inverse ≅
      (pinnedFamilies A).inverse ⋙ (separation A (ValueHeap A (Val A))).times X :=
  NatIso.ofComponents (fun Z =>
    (pinnedFamilies A).inverse.mapIso (pinnedTensor ((pinnedFamilies A).inverse.obj Z) X).symm)
    (fun _ => Hom.ext fun _ => Split.Pair.ext rfl rfl)

/-- The two presentations of the function space agree naturally in the result. -/
def pinnedHom : internalHom X ⋙ (pinnedFamilies A).functor ≅
    (pinnedFamilies A).functor ⋙ internalHom ((pinnedFamilies A).functor.obj X) :=
  let e := (pinnedFamilies A).symm.toAdjunction
  let h := (separation A (Heap A)).adjunction ((pinnedFamilies A).functor.obj X)
  let v := (separation A (ValueHeap A (Val A))).adjunction X
  (e.comp v).rightAdjointUniq ((h.comp e).ofNatIsoLeft (pinnedTimes X))

def pinnedWand : (pinnedFamilies A).functor.obj (wand X Y) ≅
    wand ((pinnedFamilies A).functor.obj X) ((pinnedFamilies A).functor.obj Y) :=
  (pinnedHom X).app Y

end Comparison
end Silmaril.SSA.HeapSlice.ValueHeap
