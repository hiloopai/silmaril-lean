module

public import Silmaril.Numeric.EFT.Add.Defs
public import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Defs

/-!
# Guarded packed normalization of two binary64 words

The guard decodes both magnitudes and requires the larger one first.
The three binary64 operations in `EFT.Add.fastTwoSum` round separately
to nearest, ties to even, with gradual underflow. Only the high result
needs a finiteness check. Both output zeros are canonicalized.

The fallback uses `Checked.ofRat` on the exact sum, including for reversed
operands. Nonfinite inputs give `Checked.invalid`. Overflow rejects with
overflow and inexact. Success has empty flags because the pair is exact.
The flags of individual binary64 operations are discarded.

This wrapper is for normalization only. It specifies no hardware flags,
performance guarantee or packed product or quotient.

Check with `lake build --wfail +Silmaril.Numeric.Ieee754.DoubleDouble.Packed.Tests`.
-/

@[expose] public section

namespace Silmaril.Numeric.Ieee754.DoubleDouble.Packed

/-- Replace the negative zero encoding, preserving every other bit pattern. -/
def canonicalZero (x : Binary64) : Binary64 :=
  if x = ⟨0x8000000000000000#_⟩ then ⟨0#_⟩ else x

/-- A failed guard requests the reference path. It need not mean overflow. -/
def tryNormalize? (x : DoubleDouble) : Option DoubleDouble := do
  let a ← value? x.hi
  let b ← value? x.lo
  if |b| ≤ |a| then
    let s := EFT.Add.fastTwoSum x.hi x.lo
    let _ ← value? s.hi
    return ⟨canonicalZero s.hi, canonicalZero s.lo⟩
  else none

/-- Report the final pair's status using the checked reference policy. -/
def normalize (x : DoubleDouble) : Result (Option DoubleDouble) :=
  match tryNormalize? x with
  | some z => ⟨some z, Flags.empty⟩
  | none => x.toRat?.elim Checked.invalid Checked.ofRat

end Silmaril.Numeric.Ieee754.DoubleDouble.Packed
