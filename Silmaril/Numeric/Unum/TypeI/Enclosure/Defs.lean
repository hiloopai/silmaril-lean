module

public import Silmaril.Numeric.Unum.TypeI.Defs
public import Silmaril.Numeric.Approx.Core.Defs

/-! # Set-valued interpretation of a single Type I word -/

@[expose] public section

namespace Silmaril.Numeric.Unum.TypeI.Word

open Approx

variable {E : Env}

/-- Gaps and rays contain only finite reals. Both bounds are excluded. -/
def observations (x : Word E) : Set Value :=
  match x.kind with
  | .point => {toValue (if x.sign then -x.near.toRat else x.near.toRat)}
  | .gap => Value.finite '' (if x.sign then Set.Ioo (-x.far.toReal) (-x.near.toReal)
                                      else Set.Ioo x.near.toReal x.far.toReal)
  | .ray => Value.finite '' (if x.sign then Set.Iio (-x.near.toReal) else Set.Ioi x.near.toReal)
  | .infinity => {if x.sign then Value.negInf else Value.posInf}
  | .nan => {.nan}

instance : Enclosure (Word E) := ⟨observations⟩

end Silmaril.Numeric.Unum.TypeI.Word
