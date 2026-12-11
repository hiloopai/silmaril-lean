module

public import Silmaril.Logic.Lem.Pattern.Primitives.Defs

/-! # Positional patterns on an instantiated vector family -/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern

open Core

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n k : Nat}

def sliceIndex (start width : Nat) (fits : start + width ≤ k) (i : Fin width) : Fin k :=
  ⟨start + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt start) fits⟩

/-- Widths are specialized before matching. The slice law fixes concatenation order. -/
structure VectorFamily (M : Model F) (n : Nat) where
  elem : Ty n
  ty : Nat → Ty n
  index : (k : Nat) → Fin k → Field M (ty k) elem
  slice : (k start width : Nat) → start + width ≤ k → Field M (ty k) (ty width)
  ext : ∀ k (δ : TyEnv n) (x y : Val δ (ty k)),
    (∀ i, (index k i).get.value M δ x = (index k i).get.value M δ y) → x = y
  slice_index : ∀ k start width fits (δ : TyEnv n) (x : Val δ (ty k)) (i : Fin width),
    (index width i).get.value M δ ((slice k start width fits).get.value M δ x) =
      (index k (sliceIndex start width fits i)).get.value M δ x

structure VectorInfo (M : Model F) (a : Ty n) where
  family : VectorFamily M n
  width : Nat
  type_eq : family.ty width = a

def VectorFamily.elements (V : VectorFamily M n) (ps : Fin k → Pat M V.elem) :
    Pat M (V.ty k) :=
  (List.ofFn fun i => Pat.via (V.index k i).view (ps i)).foldr Pat.both .wild

def VectorFamily.segment (V : VectorFamily M n) (start width : Nat) (fits : start + width ≤ k)
    (p : Pat M (V.ty width)) : Pat M (V.ty k) :=
  .via (V.slice k start width fits).view p

end Silmaril.Logic.Lem.Pattern
