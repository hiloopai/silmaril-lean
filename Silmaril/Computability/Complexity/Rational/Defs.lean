module

public import Silmaril.Computability.Complexity.Set
public import Silmaril.Computability.Complexity.SetComputable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Rational and real views of Nat classes

A class `K : Set (Set Nat)` is transported to subsets of any type `α` along a
decoder `decode : Nat → α` by preimage: `S ∈ pull decode K` exactly when the
Nat language `decode ⁻¹' S` of codes lands in `K`. This is an extensional
definition. It says nothing about the cost of decoding; resource-sensitive
comparisons between two decoders go through an explicit Nat-to-Nat translation
together with a proved closure of `K` under preimage along it.

A real number `x` is presented by its strict lower Dedekind cut
`lowerCut x = {q : ℚ | (q : ℝ) < x}`. Given a rational decoder, `natCut`
is the Nat language of codes of rationals in that cut, and `RealIn decode K x`
says that this language lies in `K`.

The explicit presentation `decodeRat` reads a code `Nat.pair a b` as the
fraction `decodeInt a / (b + 1)`: a signed numerator, in the zigzag order
`0, -1, 1, -2, 2, …`, over a positive denominator. Every rational has the
reduced code `encodeRat q`. The natural numbers sit inside through `natCode`,
and `natRange`/`natRetract` recognise and read back the codes whose value is a
natural number. The inclusion `Nat → ℚ` is therefore not a bare preimage
transport: carrying a Nat language `L` to `natToRat L` needs closure of the
class under that range-and-retraction construction (`RetractClosed`), and
the converse needs closure under preimage along the section (`PreimageClosed`).
-/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

abbrev RatSet := Set ℚ
abbrev RatClass := Set RatSet

/-- Transport of a Nat class along a decoder, by preimage. -/
def pull {α : Type*} (decode : Nat → α) (K : Class) : Set (Set α) :=
  {S | decode ⁻¹' S ∈ K}

/-- `K` is closed under preimage along `f`. -/
def PreimageClosed (K : Class) (f : Nat → Nat) : Prop := ∀ L ∈ K, f ⁻¹' L ∈ K

/-- `K` is closed under restricting to the codes `range` and reading them back
through `retract`. -/
def RetractClosed (K : Class) (range : NatSet) (retract : Nat → Nat) : Prop :=
  ∀ L ∈ K, {m | m ∈ range ∧ retract m ∈ L} ∈ K

/-- A Nat language as a set of rationals, through the inclusion `Nat → ℚ`. -/
def natToRat (L : NatSet) : RatSet := (fun n : Nat => (n : ℚ)) '' L

/-- How a rational decoder presents the natural numbers: a section `code`, the
codes `range` whose value is a natural number, and a retraction reading them
back. -/
structure NatEmbedding (decode : Nat → ℚ) where
  code : Nat → Nat
  decode_code : ∀ n, decode (code n) = n
  range : NatSet
  mem_range : ∀ m, m ∈ range ↔ ∃ n : Nat, decode m = n
  retract : Nat → Nat
  decode_of_mem_range : ∀ m ∈ range, decode m = retract m

/-- The strict lower Dedekind cut of a real number. -/
def lowerCut (x : ℝ) : RatSet := {q | (q : ℝ) < x}

/-- The Nat language of codes of rationals strictly below `x`. -/
def natCut (decode : Nat → ℚ) (x : ℝ) : NatSet := decode ⁻¹' lowerCut x

/-- A real is in the class when the coded lower cut is. -/
def RealIn (decode : Nat → ℚ) (K : Class) (x : ℝ) : Prop := natCut decode x ∈ K

/-- The reals whose coded lower cut lies in `K`. -/
def realClass (decode : Nat → ℚ) (K : Class) : Set ℝ := {x | RealIn decode K x}

/-- Zigzag reading of an integer: `0, -1, 1, -2, 2, …`. -/
def decodeInt (a : Nat) : ℤ :=
  if a % 2 = 0 then ((a / 2 : Nat) : ℤ) else -((a / 2 : Nat) : ℤ) - 1

/-- The zigzag code of an integer. -/
def encodeInt : ℤ → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Signed numerator over positive denominator: `Nat.pair a b` reads as
`decodeInt a / (b + 1)`. -/
def decodeRat (m : Nat) : ℚ := (decodeInt m.unpair.1 : ℚ) / ((m.unpair.2 : ℚ) + 1)

abbrev RatCOMPUTABLE : Set RatSet := pull decodeRat COMPUTABLE

abbrev RealCOMPUTABLE : Set ℝ := realClass decodeRat COMPUTABLE

abbrev RationalCOMPUTABLE : Set RatSet := RatCOMPUTABLE

/-- The reduced code of a rational. -/
def encodeRat (q : ℚ) : Nat := Nat.pair (encodeInt q.num) (q.den - 1)

/-- The code of a natural number under `decodeRat`. -/
def natCode (n : Nat) : Nat := Nat.pair (2 * n) 0

/-- The `decodeRat` codes whose value is a natural number. -/
def natRange : NatSet := {m | m.unpair.1 % 2 = 0 ∧ (m.unpair.2 + 1) ∣ m.unpair.1 / 2}

/-- The natural number named by a code in `natRange`. -/
def natRetract (m : Nat) : Nat := m.unpair.1 / 2 / (m.unpair.2 + 1)

end Silmaril.Computability.Complexity.ClassSet
