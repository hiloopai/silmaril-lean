module

public import Silmaril.SSA.KrishnaswamiPoolSides.Thms
public import Silmaril.SSA.RoundSides.Thms

/-! Identify Neel Krishnaswami's (F⁺) with the law used by the
independent path proofs. Both interfaces use the same native resources. -/

public section

namespace SSA.Pool.RoundSides.Cut

universe u

variable {A W F : Type u} [DecidableEq A]

/-- Both APIs count handles, lock cells and run tokens by their keys. -/
theorem keys_eq (p : Part A W F) : keys p = SC.Pool.tk p := rfl

/-- The author's (F⁺) is exactly the fixed-key hypothesis of the independent proofs. -/
theorem same_iff_fixed (sem : F → Set (Part A W F)) : SC.Pool.TokSame sem ↔ FixedKeys sem :=
  Iff.rfl

end SSA.Pool.RoundSides.Cut
