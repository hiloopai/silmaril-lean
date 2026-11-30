module

public import Silmaril.Calculi.PCF.Godel.Thms
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

@[expose] public section

namespace Silmaril.Calculi.PCF.Godel

/-- Halting for natural codes of closed, sequential PCF terms of type `nat`. -/
def NatHalts : Nat → Prop := EncodedHalts (termNat false [] .nat)

end Silmaril.Calculi.PCF.Godel
