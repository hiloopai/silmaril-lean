module

public import Silmaril.Numeric.EFT.Add.Defs

/-! Packed TwoProductFMA with a per-operation exactness check. -/

@[expose] public section

namespace Silmaril.Numeric.EFT.Product.Fused

open Ieee754

variable {F : Std.Interchange}

/-- Round the product, then compute the correction with one actual FMA. -/
def twoProd (a b : Binary F) : Add.Sum F :=
  let h := a * b
  ⟨h, Binary.fma a b (-h)⟩

/-- Reject a nonfinite high word before running the FMA. Test only the
correction's inexact flag. The multiplication itself may be inexact. -/
def checked? (a b : Binary F) : Option (Add.Sum F) :=
  let h := a * b
  if h.fields.exp = F.expMax then none
  else
    let l := Binary.fmaWith .nearestTiesToEven a b (-h)
    if l.flags.inexact then none else some ⟨h, l.value⟩

end Silmaril.Numeric.EFT.Product.Fused
