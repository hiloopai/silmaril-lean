module

public import Silmaril.Dwarf.Location.Observation.Defs

/-! # Local correspondence by projecting an independent value into pieces -/

@[expose] public section

namespace Silmaril.Dwarf.Location.Pieces

/-- Compare each claimed fragment with the corresponding bits of the expected
object. The last division must leave no high bits. A hole never matches. -/
def Digits : List Part → Nat → Prop
  | [], x => x = 0
  | p :: ps, x =>
    p.value = some (x % 2 ^ p.slice.bits) ∧ Digits ps (x / 2 ^ p.slice.bits)

/-- Each observed fragment fits the width declared for that fragment. -/
def Fits (p : Part) : Prop := ∀ x, p.value = some x → x < 2 ^ p.slice.bits

def Agrees (e : Expected) (ps : List Part) : Prop :=
  Digits ps e.value ∧ (e.layout = none ∨ e.layout = some (ps.map Part.slice))

end Silmaril.Dwarf.Location.Pieces
