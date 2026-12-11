module

public import Silmaril.Numeric.Unum.TypeI.Enclosure.Defs
public import Silmaril.Numeric.Approx.Literal.Defs
public import Silmaril.Numeric.Ieee754.Bisection

/-! # Rational and decimal input at both maximum Type I widths -/

@[expose] public section

namespace Silmaril.Numeric.Unum.TypeI

namespace Env

/-- Last finite magnitude field. The next index is reserved. -/
def last (E : Env) : ℕ :=
  let b := 2 ^ (2 ^ E.fs)
  (2 ^ (2 ^ E.es) - 1) * b + (b - 2)

/-- Lattice coordinate, extended beyond the word range for order proofs.
Only indices up to `last` represent finite points at full width. -/
def coord (E : Env) (i : ℕ) : ℚ :=
  let t := 2 ^ E.fs
  (Word.magnitude (2 ^ E.es) t (i / 2 ^ t) (i % 2 ^ t)).toRat

/-- Saturating lower index for a nonnegative magnitude. -/
def lower (E : Env) (a : ℚ) : ℕ :=
  if E.coord E.last ≤ a then E.last
  else Ieee754.Bisection.lastLE E.coord a 0 E.last

/-- Membership in the finite signed grid at both maximum widths. -/
def OnGrid (E : Env) (q : ℚ) : Prop := ∃ i ≤ E.last, E.coord i = |q|

end Env

namespace Word

/-- Set the ubit exactly when the lower coordinate differs from the input.
At the last finite coordinate this selects an open ray. -/
def ofRat (E : Env) (q : ℚ) : Word E :=
  let w := 2 ^ E.es
  let t := 2 ^ E.fs
  let i := E.lower |q|
  ⟨decide (q < 0), w, t, i / 2 ^ t % 2 ^ w, i % 2 ^ t, decide (E.coord i ≠ |q|),
    ⟨Nat.two_pow_pos _, le_rfl⟩, ⟨Nat.two_pow_pos _, le_rfl⟩,
    Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Signed integer coefficient and signed decimal exponent. -/
def ofDecimal (E : Env) (m e : ℤ) : Word E := ofRat E ((m : ℚ) * 10 ^ e)

variable {E : Env}

instance (n : ℕ) : OfNat (Word E) n := ⟨ofRat E n⟩

instance : OfScientific (Word E) where
  ofScientific m s e := ofRat E (Approx.Literal.mk false m s e).magnitude

/-- Reflect a numeric word, including a signed zero. The NaN bit selects a
signaling class, so leave both NaN encodings unchanged. -/
instance : Neg (Word E) where
  neg x := {x with sign := if x.kind = .nan then x.sign else !x.sign}

end Word
end Silmaril.Numeric.Unum.TypeI
