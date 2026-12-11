module

import Silmaril.Numeric.Expansion.Integration.Orient2d.Packed.Thms

/-! Three adaptive stages and the two guarded product modes on packed binary64. -/

namespace Silmaril.Numeric.Expansion.Orient2d.Packed

open Silmaril.Numeric.Ieee754 (Binary64)
open Predicate.Packed (Point64)

private def origin : Point64 := ⟨0, -0⟩
private def next : Binary64 := ⟨0x3ff0000000000001#_⟩

-- Four ulps pass the first filter. Three require expansion refinement.
example : orient2d .split ⟨1, 1⟩ ⟨1, ⟨0x3ff0000000000004#_⟩⟩ origin =
      some ⟨.gt, .filter⟩ ∧
    orient2d .split ⟨1, 1⟩ ⟨1, ⟨0x3ff0000000000003#_⟩⟩ origin =
      some ⟨.gt, .refinement⟩ := by decide +kernel

-- Cancellation leaves only a product residual of -2^-104.
private def a : Point64 := ⟨next, 1⟩
private def b : Point64 := ⟨1, ⟨0x3feffffffffffffe#_⟩⟩

example : expand? (backend .split) a b origin = some ⟨.heads, [⟨0xb970000000000000#_⟩]⟩ ∧
    orient2d .fused a b origin = some ⟨.lt, .refinement⟩ := by decide +kernel

-- The two separated words of (1 + 2^-52)^2 - 1 survive in increasing order.
example : expand? (backend .split) a ⟨1, next⟩ origin =
    some ⟨.heads, [⟨0x3970000000000000#_⟩, ⟨0x3cc0000000000000#_⟩]⟩ := by decide +kernel

-- The packed filter's rounded center is positive, but the true orientation is negative.
private def below : Binary64 := ⟨0x3feffffffffffff6#_⟩
private def u : Binary64 := ⟨0x3ca0000000000000#_⟩

example : orient2d .split ⟨below, below⟩ ⟨next, next⟩ ⟨0, -u⟩ =
    some ⟨.lt, .refinement⟩ := by decide +kernel

private def stage (m : ProductMode) (a b c : Point64) :=
  (expand? (backend m) a b c).map Result.stage

private def base : Point64 := ⟨-1, -1⟩
private def e : Binary64 := ⟨0x3c30000000000000#_⟩ -- 2^-60
private def p : Point64 := ⟨⟨0x3c40000000000000#_⟩, e⟩
private def q : Point64 := ⟨e, ⟨0x3cb0000000000000#_⟩⟩

-- Heads dominate nonzero tails. Then a linear term dominates a nonzero quadratic term.
example : stage .split p q base = some .heads ∧
    orient2d .split p q base = some ⟨.gt, .refinement⟩ := by decide +kernel

example : stage .split p ⟨e, e⟩ base = some .linear ∧
    orient2d .split p ⟨e, e⟩ base = some ⟨.gt, .refinement⟩ := by decide +kernel

-- Both earlier stages cancel. Only -e^2 survives. Coincidence cancels all stages.
example : stage .split p ⟨e, 0⟩ base = some .full ∧
    orient2d .split p ⟨e, 0⟩ base = some ⟨.lt, .refinement⟩ := by decide +kernel

example : expand? (backend .fused) p p base = some ⟨.full, []⟩ ∧
    orient2d .fused p p base = some ⟨.eq, .refinement⟩ := by decide +kernel

private def tiny : Binary64 := ⟨1#_⟩
private def sub : Point64 := ⟨⟨2#_⟩, tiny⟩
private def huge : Binary64 := ⟨0x7fefffffffffffff#_⟩

-- Fused products can recover the subnormal linear term and skip an unrepresentable square.
example : orient2d .split sub ⟨tiny, tiny⟩ base = some ⟨.gt, .exact⟩ ∧
    stage .fused sub ⟨tiny, tiny⟩ base = some .linear ∧
    orient2d .fused sub ⟨tiny, tiny⟩ base = some ⟨.gt, .refinement⟩ := by decide +kernel

-- The square is now required, so even the fused mode must fall back.
example : orient2d .fused sub ⟨tiny, 0⟩ base = some ⟨.lt, .exact⟩ := by decide +kernel

-- Overflow in the translated head, and overflow in a required product.
example : orient2d .split ⟨huge, huge⟩ ⟨0, tiny⟩ ⟨-huge, -huge⟩ =
      some ⟨.gt, .exact⟩ ∧
    orient2d .fused ⟨huge, 0⟩ ⟨0, huge⟩ origin = some ⟨.gt, .exact⟩ := by decide +kernel

-- The head is finite, but the virtual addend overflows. The grid recovers collinearity.
private def offset : Binary64 := ⟨0xfca8000000000000#_⟩

example : Filter.Finite (offset + huge) ∧
    differences? (backend .fused) ⟨offset, 0⟩ origin ⟨-huge, 0⟩ = none ∧
    orient2d .fused ⟨offset, 0⟩ origin ⟨-huge, 0⟩ = some ⟨.eq, .exact⟩ := by decide +kernel

example : orient2d .split a b ⟨⟨0xfff0000000000000#_⟩, 0⟩ = none ∧
    orient2d .fused ⟨1, ⟨0x7ff0000000000001#_⟩⟩ b origin = none := by decide +kernel

end Silmaril.Numeric.Expansion.Orient2d.Packed
