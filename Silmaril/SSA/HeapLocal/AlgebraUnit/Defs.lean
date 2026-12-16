module

public import Silmaril.SSA.HeapLocal.FreeTensor.Thms

/-! # The free algebra at the empty footprint -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

noncomputable abbrev one (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool) :=
  Free b (HeapSlice.unit A H)

abbrev dropLeft (U : Family A H) : Hom (tensor (HeapSlice.unit A H) U) U :=
  ((laws A H).leftUnitor U).hom

abbrev addLeft (U : Family A H) : Hom U (tensor (HeapSlice.unit A H) U) :=
  ((laws A H).leftUnitor U).inv

abbrev dropRight (U : Family A H) : Hom (tensor U (HeapSlice.unit A H)) U :=
  ((laws A H).rightUnitor U).hom

omit [DecidableEq A] [Infinite A] [Store A H] in
theorem drop_add (U : Family A H) : (dropLeft U).comp (addLeft U) = Hom.id _ :=
  ((laws A H).leftUnitor U).hom_inv_id

omit [DecidableEq A] [Infinite A] [Store A H] in
theorem drop_inj {f g : Hom U V} (e : (dropLeft U).comp f = (dropLeft U).comp g) : f = g :=
  congrArg (addLeft U).comp e

noncomputable def unitBox (X : Alg A H b) :
    Chart (tensor (HeapSlice.unit A H) X.A) (tensorAlg (one A H b) X) :=
  box (seeds b _) (full X)

noncomputable def insertUnit (X : Alg A H b) : Chart X.A (tensorAlg (one A H b) X) :=
  (addLeft X.A).comp (unitBox X)

theorem insertUnit_fac (X : Alg A H b) : (dropLeft X.A).comp (insertUnit X) = unitBox X := by
  rw [insertUnit, ← comp_assoc, drop_add]; rfl

end Silmaril.SSA.HeapLocal.Algebra
