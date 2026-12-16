module

public import Silmaril.SSA.HeapSlice.Classifier
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Boolean subobjects of the heap slice

A stronger form of Neel Krishnaswami's §2.6 assertion. The actual
subobject order is isomorphic to the powerset of the permutation orbits.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

variable {A W : Type} [Nominal A W] {X U V : Family A W}

namespace Predicate

instance : PartialOrder (Predicate X) where
  le P Q := ∀ x, P x → Q x
  le_refl _ _ := id
  le_trans _ _ _ h k x p := k x (h x p)
  le_antisymm _ _ h k := ext fun x => ⟨h x, k x⟩

theorem range_le (f : U ⟶ X) (g : V ⟶ X) [Mono f] [Mono g] (h : Subobject.mk f ≤ Subobject.mk g) :
    range f ≤ range g := fun _ ⟨x, e⟩ =>
  ⟨Subobject.ofMkLEMk f g h x, (congr_apply (Subobject.ofMkLEMk_comp h) x).trans e⟩

theorem mk_le_iff (f : U ⟶ X) (g : V ⟶ X) [Mono f] [Mono g] :
    Subobject.mk f ≤ Subobject.mk g ↔ range f ≤ range g :=
  ⟨range_le f g, fun h =>
    Subobject.mk_le_mk_of_comm _ (liftThrough_comp g f (fun u => h _ ⟨u, rfl⟩))⟩

theorem mk_eq_iff (f : U ⟶ X) (g : V ⟶ X) [Mono f] [Mono g] :
    Subobject.mk f = Subobject.mk g ↔ range f = range g := by
  simp only [le_antisymm_iff, mk_le_iff]

/-- Every subobject is uniquely represented by an equivariant subset. -/
noncomputable def subobjects (X : Family A W) : Subobject X ≃o Predicate X where
  toFun S := range S.arrow
  invFun P := Subobject.mk P.incl
  left_inv S := ((mk_eq_iff ..).mpr (range_incl _)).trans (Subobject.mk_arrow S)
  right_inv P := ((mk_eq_iff ..).mp (Subobject.mk_arrow (Subobject.mk P.incl))).trans (range_incl P)
  map_rel_iff' {S T} := by
    change range S.arrow ≤ range T.arrow ↔ S ≤ T
    rw [← mk_le_iff, Subobject.mk_arrow, Subobject.mk_arrow]

/-- A permutation orbit of values of the family. -/
abbrev Orbit (X : Family A W) := MulAction.orbitRel.Quotient (FinPerm A) X.carrier

def descend (P : Predicate X) : Set (Orbit X) :=
  Set.ofPred <| Quotient.lift (s := MulAction.orbitRel (FinPerm A) X.carrier) P.holds
    (fun _ b ⟨π, h⟩ => h ▸ propext (P.smul_iff π b))

def ascend (s : Set (Orbit X)) : Predicate X where
  holds x := ⟦x⟧ ∈ s
  rename π x h := by simpa using h

/-- The predicates themselves form a powerset, indexed by orbits. -/
def orbits (X : Family A W) : Predicate X ≃o Set (Orbit X) where
  toFun := descend
  invFun := ascend
  left_inv _ := rfl
  right_inv _ := Set.ext fun a => Quotient.inductionOn a (fun _ => Iff.rfl)
  map_rel_iff' := ⟨fun h x => h (a := ⟦x⟧), fun h a => Quotient.inductionOn a h⟩

end Predicate

noncomputable def orbitSubobjects (X : Family A W) : Subobject X ≃o Set (Predicate.Orbit X) :=
  (Predicate.subobjects X).trans (Predicate.orbits X)

/-- Expose a Boolean algebra without overriding Mathlib's order on subobjects. -/
@[instance_reducible] noncomputable def subobjectBoolean (X : Family A W) : BooleanAlgebra (Subobject X) :=
  (orbitSubobjects X).toEquiv.booleanAlgebra

theorem subobjectBoolean_le (S T : Subobject X) :
    (subobjectBoolean X).le S T ↔ S ≤ T :=
  (orbitSubobjects X).le_iff_le

end Silmaril.SSA.HeapSlice
