module

import Silmaril.Numeric.Expansion.Integration.Orient2d.Thms
import Silmaril.Numeric.Expansion.Thms

/-! Binary64 witnesses with a test-only nearest-even reference transform. -/

namespace Silmaril.Numeric.Expansion.Orient2d

open Silmaril.Numeric.Ieee754

private structure Word where
  q : ℚ
  low : ℤ
  high : ℤ
  fits : FitsAt q low high

private def negate (x : Word) : Word :=
  ⟨-x.q, x.low, x.high, by simpa [FitsAt, neg_div] using x.fits⟩

private def word? (q : ℚ) : Option Word :=
  let low := (q.num.trailingZeros : ℤ) - q.den.log2
  let high := (q.num.natAbs.log2 : ℤ) + 1 - q.den.log2
  if h : FitsAt q low high then some ⟨q, low, high, h⟩ else none

private def rn? (q : ℚ) : Option Word :=
  let fmt := Std.Interchange.binary64.fmt
  let neg := decide (q < 0)
  let y := Std.signed neg (Precision.nearest fmt neg |q|)
  if |y| > fmt.maxFinite then none else word? y

private def split? (q : ℚ) : Option (Pair Word) := do
  let hi ← rn? q
  return ⟨hi, ← rn? (q - hi.q)⟩

private def candidate : Ops Word where
  val := Word.q
  zero := ⟨0, 0, 0, by simp [FitsAt]⟩
  twoSum x y := split? (x.q + y.q)
  twoProduct x y := split? (x.q * y.q)

private def bands : Bands Word := ⟨Word.low, Word.high⟩

private def reference : Backend .binary64 Word :=
  ⟨checked candidate bands, bands, negate, fun x => word? (Filter.value x)⟩

private theorem reference_laws : Laws reference where
  read x y _ h := by
    change word? (Filter.value x) = some y at h
    simp only [word?] at h
    split at h <;> cases h
    rfl
  neg _ := rfl
  zero := rfl
  sum := checked_sumExact candidate bands
  product := checked_productExact candidate bands
  separated := checked_sumSeparated candidate bands
  fits x := x.fits

private abbrev P := Predicate.Point .binary64

example (a b c : P) :
    (orient2d reference a b c).map Predicate.Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (Predicate.orientation a b c) else none :=
  orient2d_spec reference_laws a b c

private def zero : Binary64 := ⟨0#_⟩
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def origin : P := ⟨zero, -zero⟩

example : orient2d reference ⟨one, zero⟩ ⟨zero, one⟩ origin =
    some ⟨.gt, .filter⟩ := by decide +kernel

private def stage (a b c : P) := (expand? reference a b c).map Result.stage

-- (1 + 2^-52)(1 - 2^-52) - 1 = -2^-104. Only the product residual survives.
private def a : P := ⟨⟨0x3ff0000000000001#_⟩, one⟩
private def b : P := ⟨one, ⟨0x3feffffffffffffe#_⟩⟩

example : stage a b origin = some .heads ∧
    orient2d reference a b origin = some ⟨.lt, .refinement⟩ := by decide +kernel

-- Translate by (-1,-1). Write e = 2^-56. All small offsets round out of 1.
private def e : Binary64 := ⟨0x3c70000000000000#_⟩
private def p : P := ⟨⟨0x3c80000000000000#_⟩, e⟩
private def base : P := ⟨-one, -one⟩
private def q : P := ⟨e, ⟨0x3d70000000000000#_⟩⟩

-- A head determinant of 2^-40 dominates nonzero omitted products.
example : stage p q base = some .heads ∧
    orient2d reference p q base = some ⟨.gt, .refinement⟩ := by decide +kernel

-- Equality at high(x) + high(y) = low(first) - 3 is safe. One bit closer is not.
example : stage p ⟨e, ⟨0x3cd0000000000000#_⟩⟩ base = some .heads ∧
    stage p ⟨e, ⟨0x3cc0000000000000#_⟩⟩ base = some .linear := by decide +kernel

-- Linear part e, omitted quadratic part e^2.
example : stage p ⟨e, e⟩ base = some .linear ∧
    orient2d reference p ⟨e, e⟩ base = some ⟨.gt, .refinement⟩ := by decide +kernel

-- Both earlier expansions cancel exactly. The determinant is -e^2.
example : stage p ⟨e, zero⟩ base = some .full ∧
    orient2d reference p ⟨e, zero⟩ base = some ⟨.lt, .refinement⟩ := by decide +kernel

example : stage p p base = some .full ∧
    orient2d reference p p base = some ⟨.eq, .refinement⟩ := by decide +kernel

private def tiny : Binary64 := ⟨1#_⟩
private def huge : Binary64 := ⟨0x7fefffffffffffff#_⟩

-- A quadratic product far below range can be skipped only if the linear part dominates.
private def sub : P := ⟨⟨2#_⟩, tiny⟩

example : stage sub ⟨tiny, tiny⟩ base = some .linear ∧
    orient2d reference sub ⟨tiny, tiny⟩ base = some ⟨.gt, .refinement⟩ := by decide +kernel

example : orient2d reference sub ⟨tiny, zero⟩ base =
    some ⟨.lt, .exact⟩ := by decide +kernel

-- Product below the least subnormal. Translation beyond the finite range.
example : orient2d reference ⟨tiny, zero⟩ ⟨zero, tiny⟩ origin =
    some ⟨.gt, .exact⟩ := by decide +kernel

example : orient2d reference ⟨huge, huge⟩ ⟨zero, tiny⟩ ⟨-huge, -huge⟩ =
    some ⟨.gt, .exact⟩ := by decide +kernel

example : orient2d reference ⟨⟨0x7ff8000000000000#_⟩, one⟩ b origin =
    none := by decide +kernel

end Silmaril.Numeric.Expansion.Orient2d
