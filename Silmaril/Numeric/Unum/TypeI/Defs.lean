module

public import Silmaril.Numeric.Exact.Defs

/-!
# Type I unum words

Gustafson, *The End of Error*, “The complete unum format”, pp. 55–74.
The environment fixes the two tag widths. A word carries its own field widths.
-/

@[expose] public section

namespace Silmaril.Numeric.Unum.TypeI

structure Env where
  es : Nat
  fs : Nat
  deriving DecidableEq, Repr

/-- The exponent and fraction widths are stored minus one in the utag. -/
structure Word (E : Env) where
  sign : Bool
  w : Nat
  t : Nat
  exp : Nat
  frac : Nat
  ubit : Bool
  hw : 1 ≤ w ∧ w ≤ 2 ^ E.es
  ht : 1 ≤ t ∧ t ≤ 2 ^ E.fs
  he : exp < 2 ^ w
  hf : frac < 2 ^ t
  deriving DecidableEq, Repr

namespace Word

variable {E : Env}

def width (x : Word E) : Nat := 1 + x.w + x.t + 1 + E.es + E.fs

/-- Most significant first: sign, exponent, fraction, ubit, w−1, t−1. -/
def pack (x : Word E) : Nat :=
  let m := (x.sign.toNat * 2 ^ x.w + x.exp) * 2 ^ x.t + x.frac
  ((m * 2 + x.ubit.toNat) * 2 ^ E.es + (x.w - 1)) * 2 ^ E.fs + (x.t - 1)

/-- Parse from the low end. Reject nonzero bits above the declared sign position. -/
def unpack? (E : Env) (n : Nat) : Option (Word E) :=
  let t := n % 2 ^ E.fs + 1
  let a := n / 2 ^ E.fs
  let w := a % 2 ^ E.es + 1
  let b := a / 2 ^ E.es
  let m := b / 2
  let k := m / 2 ^ t
  let s := k / 2 ^ w
  if s < 2 then
    some ⟨s == 1, w, t, k % 2 ^ w, m % 2 ^ t, b % 2 == 1,
      ⟨Nat.succ_pos _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      ⟨Nat.succ_pos _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  else none

/-- The sign of a NaN word encodes signaling (true) or quiet (false). -/
inductive Kind where
  | point | gap | ray | infinity | nan
  deriving DecidableEq, Repr

/-- Only at both maximum widths is the all-ones magnitude reserved. -/
def kind (x : Word E) : Kind :=
  let full := x.w = 2 ^ E.es ∧ x.t = 2 ^ E.fs
  if x.exp = 2 ^ x.w - 1 ∧ x.frac = 2 ^ x.t - 1 ∧ full then
    if x.ubit then .nan else .infinity
  else if x.ubit then
    if x.exp = 2 ^ x.w - 1 ∧ x.frac = 2 ^ x.t - (if full then 2 else 1)
    then .ray else .gap
  else .point

/-- The subnormal and first normal binades share a scale. Width one has bias zero. -/
def scale (w t e : Nat) : Int :=
  (max e 1 : Nat) - ((2 ^ (w - 1) - 1 : Nat) : Int) - (t : Int)

def coefficient (t e f : Nat) : Nat := if e = 0 then f else 2 ^ t + f

/-- Unsigned lattice coordinate. The exceptional patterns are handled by `kind`. -/
def magnitude (w t e f : Nat) : Dyadic :=
  Exact.Dyadic.ofScaled (coefficient t e f) (scale w t e)

/-- Near endpoint magnitude for points, gaps and rays. -/
def near (x : Word E) : Dyadic := magnitude x.w x.t x.exp x.frac

/-- Far endpoint magnitude for a bounded gap only. The carry identity is in `Thms`. -/
def far (x : Word E) : Dyadic := magnitude x.w x.t x.exp (x.frac + 1)

end Word
end Silmaril.Numeric.Unum.TypeI
