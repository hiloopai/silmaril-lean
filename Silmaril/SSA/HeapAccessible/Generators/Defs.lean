module

public import Silmaril.SSA.HeapAccessible.Support.Thms

/-! # Finite tuples as generators of the nominal slice -/

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
/-- A finite set of names together with a footprint supported by those names. -/
structure Shape (A H : Type) [Nominal A H] where
  names : Finset A
  heap : H
  supports : Supports (↑names : Set A) heap

variable {A H : Type} [Nominal A H] (s : Shape A H)

/-- Two permutations describe the same tuple when they agree on its entries. -/
def tupleSetoid : Setoid (FinPerm A) where
  r π ρ := ∀ a ∈ s.names, π a = ρ a
  iseqv := ⟨fun _ _ _ => rfl, fun h a ha => (h a ha).symm, fun h k a ha => (h a ha).trans (k a ha)⟩

def Tuple := Quotient (tupleSetoid s)

def tuple (π : FinPerm A) : Tuple s := Quotient.mk _ π

def actTuple (π : FinPerm A) : Tuple s → Tuple s :=
  Quotient.map (π * ·) (fun _ _ h a ha => congrArg π (h a ha))

instance : Nominal A (Tuple s) where
  smul := actTuple s
  one_smul := Quotient.ind fun π => congrArg (tuple s) (one_mul π)
  mul_smul π ρ := Quotient.ind fun σ => congrArg (tuple s) (mul_assoc π ρ σ)
  exists_supports := Quotient.ind fun π =>
    ⟨s.names.map π.toEmbedding, fun _ h =>
      Quotient.sound fun a ha => h (π a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)⟩

def applyTuple {Z : Type} [Nominal A Z] (z : Z) (h : Supports (↑s.names : Set A) z) : Tuple s → Z :=
  Quotient.lift (· • z) (fun _ _ he => h.smul_eq_of_eqOn he)

/-- The orbit of an injective tuple, over the corresponding orbit of the footprint. -/
@[implicit_reducible] def probe : Family A H where
  carrier := Tuple s
  fp := applyTuple s s.heap s.supports
  fp_smul π := Quotient.ind fun ρ => mul_smul π ρ s.heap

def origin : probe s := tuple s 1

theorem origin_fp : (probe s).fp (origin s) = s.heap := one_smul (FinPerm A) s.heap

theorem origin_support : Supports (↑s.names : Set A) (origin s) :=
  fun _ h => Quotient.sound fun a ha => h a ha

theorem act_origin (π : FinPerm A) : π • origin s = tuple s π := congrArg (tuple s) (mul_one π)

variable {X : Family A H}

/-- An element supported by the specified names extends uniquely along renaming. -/
def fromProbe (x : X) (h : Supports (↑s.names : Set A) x) (e : X.fp x = s.heap) : probe s ⟶ X where
  toFun := applyTuple s x h
  map_smul π := Quotient.ind fun ρ => mul_smul π ρ x
  map_fp := Quotient.ind fun π => (X.fp_smul π x).trans (congrArg (π • ·) e)

theorem fromProbe_origin (x : X) (h : Supports (↑s.names : Set A) x) (e : X.fp x = s.heap) :
    fromProbe s x h e (origin s) = x := one_smul (FinPerm A) x

theorem probe_ext {f g : probe s ⟶ X} (h : f (origin s) = g (origin s)) : f = g :=
  Hom.ext (Quotient.ind fun π => by
    change f (tuple s π) = g (tuple s π)
    rw [← act_origin, Hom.map_smul, Hom.map_smul, h])

variable [DecidableEq A] [Infinite A]

noncomputable def shapeOf (x : X) : Shape A H where
  names := supp x
  heap := X.fp x
  supports π h := (X.fp_smul π x).symm.trans (congrArg X.fp (supp_supports x π h))

noncomputable def nameElement (x : X) : probe (shapeOf x) ⟶ X :=
  fromProbe _ x (supp_supports x) rfl

theorem nameElement_origin (x : X) : nameElement x (origin (shapeOf x)) = x :=
  one_smul (FinPerm A) x

end Silmaril.SSA.HeapAccessible
