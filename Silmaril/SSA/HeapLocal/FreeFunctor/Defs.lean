module

public import Silmaril.SSA.HeapLocal.Closed.Thms

/-! # The free heap algebra functor on separating footprints -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

noncomputable abbrev freeMap (b : Bool) (f : Hom U V) : Free b U ⟶ Free b V :=
  (free A H b).map f

theorem image_free (b : Bool) (f : Hom U V) :
    image (seeds b U) (freeMap b f) = f.comp (seeds b V) :=
  ((monadOver A H b).η.naturality f).symm

end Silmaril.SSA.HeapLocal.Algebra
