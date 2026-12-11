module

import Silmaril.Machine.VectorMath.Lanes.Thms

open Silmaril.Machine.VectorMath Silmaril.Numeric Silmaril.Numeric.Ieee754

-- Select the mask and passthrough at the reversed index.
example {s : Sve.Shape} (pg : Sve.Pred s) (x y : Sve.Data s) (i : Fin s.lanes) :
    Sve.rev (Sve.add pg x x y) i = if pg i.rev then x i.rev + y i.rev else x i.rev := by
  simp only [devectorize]

example {s : Rvv.Shape} (c : Rvv.Control s) (ones : Rvv.Mask s) (acc x y : Rvv.Data s)
    (i : Fin s.vlmax) (h : c.active i = true) :
    Rvv.vmacc c ones acc x y i = acc i + x i * y i := by
  simp only [devectorize, h, ↓reduceIte]

example {e : Element} (f : FP.Format e) (m : FP.ArmMode) (x y z : FP.Values f.ieee (Neon.lanes e))
    (i : Fin (Neon.lanes e)) :
    (Neon.fp f m (.fma x y z) i).value = (Binary.fmaWith m.val (x i) (y i) (z i)).value := by
  simp only [devectorize]

example {s : Sve.Shape} (f : FP.Format s.element) (m : FP.ArmMode) (pg : Sve.Pred s)
    (off : FP.Values f.ieee s.lanes) (x : FP.Integers f.ieee s.lanes) (i : Fin s.lanes) :
    Vec.IEEE.values (Sve.fp f m pg off (.signed x)) i =
      if pg i then (Binary.ofIntWith m.val (x i).toInt).value else off i := by
  simp only [devectorize]

example {s : Rvv.Shape} (f : FP.Format s.sew) (m : RoundingMode) (c : Rvv.Control s)
    (ones : Rvv.Mask s) (x y old : FP.Values f.ieee s.vlmax) (i : Fin s.vlmax) :
    Vec.IEEE.flags (Rvv.fp f m c ones old (.div x y)) i =
      if c.active i then (Binary.divWith m (x i) (y i)).flags else Flags.empty := by
  simp only [devectorize]
