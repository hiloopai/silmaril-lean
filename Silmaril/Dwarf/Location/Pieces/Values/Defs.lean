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

/-- Bit extraction by division, with the low bit at offset zero. -/
def fragment (place : Place) (bits off x skip : Nat) : Part :=
  ⟨⟨place, bits, off⟩, some ((x / 2 ^ skip) % 2 ^ bits)⟩

/-- Independent slice semantics. Memory observations concern only the
bytes intersecting the slice. Register pieces assume low-bit placement. -/
def Obtains (m : Machine) (fb : Option Nat) (f : Piece) (p : Part) : Prop :=
  let n := f.bits
  let k := f.offset
  0 < n ∧ n ≤ maxBits ∧ match f.source with
  | .absent => p = ⟨⟨.absent, n, k⟩, none⟩
  | .register r => k + n ≤ m.size.bits ∧ ∃ x, m.reg r = some x ∧
      p = fragment (.register r) n k (x % m.size.modulus) k
  | .value (ty := ty) e => k + n ≤ (ty.size m.size).bits ∧
      ∃ x, e.eval m fb = .ok x ∧ p = fragment .value n k x k
  | .memory e => ∃ a x, e.eval m fb = .ok a ∧
      m.load (a + k / 8) ((k % 8 + n + 7) / 8) = .ok x ∧
      p = fragment (.memory a) n k x (k % 8)
  | .implicit bs => k + n ≤ 8 * bs.length ∧
      p = fragment .value n k (littleValue ((bs.drop (k / 8)).take ((k % 8 + n + 7) / 8))) (k % 8)

inductive ObtainsAll (m : Machine) (fb : Option Nat) : List Piece → List Part → Prop
  | nil : ObtainsAll m fb [] []
  | cons {f p fs ps} (head : Obtains m fb f p) (tail : ObtainsAll m fb fs ps) :
      ObtainsAll m fb (f :: fs) (p :: ps)

def Observes (d : Description) (m : Machine) (fb : Option Nat) (bits : Nat)
    (ps : List Part) : Prop :=
  match d with
  | .whole s => ∃ p, Obtains m fb ⟨s, bits, 0⟩ p ∧ ps = [p]
  | .composite fs => 0 < bits ∧ bits ≤ maxBits ∧ (fs.map Piece.bits).sum = bits ∧
      ObtainsAll m fb fs ps

end Silmaril.Dwarf.Location.Pieces
