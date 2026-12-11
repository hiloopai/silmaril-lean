module

import Silmaril.Numeric.Expansion.Predicate.Packed.Thms
import Silmaril.Numeric.Expansion.Integration.Orient2d.Thms

/-! # Packed binary64 first-filter decisions and range failures -/

namespace Silmaril.Numeric.Expansion.Predicate.Packed

open Silmaril.Numeric.Ieee754 Filter.Packed

private def zero : Binary64 := ⟨0#_⟩
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def origin : Point64 := ⟨zero, -zero⟩
private def east : Point64 := ⟨one, zero⟩
private def north : Point64 := ⟨zero, one⟩

example : estimate? east north origin = some ⟨one, ccwerrboundA⟩ ∧
    orient2d east north origin = some ⟨.gt, .filter⟩ ∧
    orient2d north east origin = some ⟨.lt, .filter⟩ := by decide +kernel

example : orient2d east ⟨-one, -zero⟩ origin = some ⟨.eq, .exact⟩ := by decide +kernel

-- A strict test on both sides of the threshold.
example : (Estimate.mk one one).sign? = none ∧
    (Estimate.mk (-one) one).sign? = none := by decide +kernel

-- Three ulps at 1 fall below the rounded threshold for these nearly equal products.
-- Four ulps suffice, well inside the common-scale filter's uncertainty interval.
example : orient2d ⟨one, one⟩ ⟨one, ⟨0x3ff0000000000003#_⟩⟩ origin =
      some ⟨.gt, .exact⟩ ∧
    orient2d ⟨one, one⟩ ⟨one, ⟨0x3ff0000000000004#_⟩⟩ origin =
      some ⟨.gt, .filter⟩ := by decide +kernel

-- (1 + 2^-52)(1 - 2^-52) rounds to 1. The exact determinant is -2^-104.
private def next : Binary64 := ⟨0x3ff0000000000001#_⟩
private def a : Point64 := ⟨next, one⟩
private def b : Point64 := ⟨one, ⟨0x3feffffffffffffe#_⟩⟩

example : (estimate? a b origin).map Estimate.center = some zero ∧
    orient2d a b origin = some ⟨.lt, .exact⟩ := by decide +kernel

-- Translation and product rounding reverse the sign. With u = 2^-53,
-- p = (1-10u, 1-10u), q = (1+2u, 1+2u), r = (0,-u). D = -12u^2.
private def below : Binary64 := ⟨0x3feffffffffffff6#_⟩
private def eps : Binary64 := ⟨0x3ca0000000000000#_⟩
private def p : Point64 := ⟨below, below⟩
private def q : Point64 := ⟨next, next⟩
private def r : Point64 := ⟨zero, -eps⟩

example : (estimate? p q r).map Estimate.center = some eps ∧
    orient2d p q r = some ⟨.lt, .exact⟩ := by decide +kernel

-- Both |L| + |R| and A times that rounded sum round down.
private def halfPlus : Binary64 := ⟨0x3fe0000000000009#_⟩

example : sumAbs? one halfPlus = some ⟨0x3ff8000000000004#_⟩ ∧
    estimate? ⟨one, one⟩ ⟨halfPlus, one⟩ origin =
      some ⟨⟨0x3fdfffffffffffee#_⟩, ⟨0x3cc2000000000006#_⟩⟩ := by decide +kernel

-- Differences, products, the final subtraction and the absolute sum can each overflow.
private def huge : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def large : Point64 := ⟨huge, huge⟩

example : sub? huge (-huge) = none ∧ mul? huge huge = none ∧
    orient2d ⟨huge, zero⟩ ⟨-huge, huge⟩ ⟨-huge, zero⟩ =
      some ⟨.gt, .exact⟩ := by decide +kernel

example : orient2d large ⟨-one, one⟩ origin = some ⟨.gt, .exact⟩ ∧
    sumAbs? huge huge = none ∧
    orient2d large ⟨one, one⟩ origin = some ⟨.eq, .exact⟩ := by decide +kernel

-- A subnormal difference, a nonzero product rounded to zero, and a tiny threshold.
private def tiny : Binary64 := ⟨1#_⟩
private def normal : Binary64 := ⟨0x0010000000000000#_⟩

example : sub? tiny zero = none ∧ mul? normal normal = none ∧
    mul? ccwerrboundA normal = none := by decide +kernel

example : orient2d ⟨tiny, zero⟩ ⟨zero, tiny⟩ origin = some ⟨.gt, .exact⟩ ∧
    orient2d ⟨normal, zero⟩ north origin = some ⟨.gt, .exact⟩ := by decide +kernel

-- Subnormal inputs can give safe normal differences. Adjacent normals can give
-- an unsafe subnormal difference.
example : orient2d ⟨tiny, zero⟩ ⟨one, one⟩ east = some ⟨.lt, .filter⟩ ∧
    sub? ⟨0x0010000000000001#_⟩ normal = none := by decide +kernel

-- Just below the normal range, the midpoint rounds up to the least normal.
example : mul? normal ⟨0x3fefffffffffffff#_⟩ = some normal := by decide +kernel

example : orient2d ⟨⟨0x7ff0000000000000#_⟩, one⟩ north origin = none ∧
    orient2d east north ⟨zero, ⟨0x7ff0000000000001#_⟩⟩ = none := by decide +kernel

-- A successful intermediate decision, a miss, and precedence of the first filter.
private def coincident : Refinement .binary64 := fun x _ z => if x = z then some .eq else none

example : orient2dWith coincident east north east = some ⟨.eq, .refinement⟩ ∧
    orient2dWith coincident a b origin = some ⟨.lt, .exact⟩ ∧
    orient2dWith coincident east north origin = some ⟨.gt, .filter⟩ := by decide +kernel

-- An expansion backend satisfying its own laws plugs directly into the second stage.
example {α : Type} (k : Orient2d.Backend .binary64 α) (hk : Orient2d.Laws k)
    (x y z : Point64) :
    (orient2dWith (Orient2d.refine k) x y z).map Answer.sign =
      if x.Finite ∧ y.Finite ∧ z.Finite then some (orientation x y z) else none :=
  orient2dWith_spec (Orient2d.refine_sound hk) x y z

end Silmaril.Numeric.Expansion.Predicate.Packed
