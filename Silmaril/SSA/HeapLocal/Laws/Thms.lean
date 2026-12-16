module

public import Silmaril.SSA.HeapLocal.Strength.Thms

import Silmaril.Proofs.SSA.HeapLocal.Laws

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X X' Y Y' Z : Obj A} (b : Bool)

theorem strength_natural (f : Hom X X') (g : Hom Y Y') :
    (strength b X Y).comp (map b (tensorMap f g)) =
      (tensorMap f (map b g)).comp (strength b X' Y') :=
  Proofs.strength_natural b f g

/-- (S1) Compatibility with the left unitor. -/
theorem strength_unitor (Y : Obj A) :
    (strength b (HeapSlice.unit A (Heap A)) Y).comp (map b ((laws A (Heap A)).leftUnitor Y).hom) =
      ((laws A (Heap A)).leftUnitor (T b Y)).hom :=
  Proofs.strength_unitor b Y

/-- (S2) Compatibility with reassociation. -/
theorem strength_assoc (X Y Z : Obj A) :
    (strength b (tensor X Y) Z).comp (map b (reassoc X Y Z)) =
      ((reassoc X Y (T b Z)).comp (tensorMap (Hom.id X) (strength b Y Z))).comp
        (strength b X (tensor Y Z)) :=
  Proofs.strength_assoc b X Y Z

/-- (S3) Compatibility with the monad unit. -/
theorem strength_unit (X Y : Obj A) :
    (tensorMap (Hom.id X) (HeapLocal.unit b Y)).comp (strength b X Y) = HeapLocal.unit b (tensor X Y) :=
  Proofs.strength_unit b X Y

/-- (S4) Compatibility with Kleisli extension, including partial computations. -/
theorem strength_extend (X : Obj A) (f : Hom Y (T b Z)) :
    (tensorMap (Hom.id X) (extend f)).comp (strength b X Z) =
      (strength b X Y).comp (extend ((tensorMap (Hom.id X) f).comp (strength b X Z))) :=
  Proofs.strength_extend b X f

end Silmaril.SSA.HeapLocal
