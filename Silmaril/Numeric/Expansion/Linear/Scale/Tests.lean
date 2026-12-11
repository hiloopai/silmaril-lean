module

import Silmaril.Numeric.Expansion.Linear.Scale.Thms
import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms

/-! Packed scale without order or output-shape checks. -/

namespace Silmaril.Numeric.Expansion.Linear.Scale

open Ieee754 Integration.Packed
open Integration.Packed.Linear (fastCore?)

-- The full input theorem for each backend. No shape premise on product pairs.
example {xs zs : List Binary64} {a : Binary64} (hn : Normal ops bands xs)
    (h : scaleRaw? ops fastCore? xs a = some zs) : Normal ops bands zs :=
  raw_normal split_backend fast_ordered hn h

example {xs zs : List Binary64} {a : Binary64} (hn : Shape fusedOps bands .nonadjacent xs)
    (h : scaleRaw? fusedOps fastCore? xs a = some zs) : Shape fusedOps bands .strong zs :=
  nonadjacent_strong (raw_nonadjacent fused_backend fast_ordered hn h)

-- The two products overlap. Both additions emit a residual, attaining 2m words.
private def xs : List Binary64 := [⟨0x3c30000000000001#_⟩, ⟨0x3ff0000000000001#_⟩]
private def a : Binary64 := ⟨0x3ff8000000000001#_⟩
private def zs : List Binary64 :=
  [⟨0xb8dffffffffffffc#_⟩, ⟨0x3908000000000000#_⟩, ⟨0xbc9f9ffffffffffc#_⟩, ⟨0x3ff8000000000003#_⟩]

example : valid ops bands .nonadjacent xs = true := by decide +kernel
example : ¬ Integration.Packed.Linear.ScaleSpaced xs a := by decide +kernel
example : (components? ops a xs).map (valid ops bands .normal) = some false := by decide +kernel
example : dekker? xs a = some zs := by decide +kernel
example : fused? xs a = some zs := by decide +kernel
example : Shape ops bands .nonadjacent zs :=
  raw_nonadjacent (xs := xs) (a := a) split_backend fast_ordered
    (valid_iff.mp (by decide +kernel)) (by decide +kernel)

-- The one-bit pair in the input is isolated. Final cancellation leaves
-- a multi-bit carry that touches the preceding unit residual.
private def touching : List Binary64 := [0.359375, 1, -2]
private def scalar : Binary64 := 9007199254740987
private def out : List Binary64 := [0.203125, 1, -5770237022568446]
example : valid ops bands .strong touching = true := by decide +kernel
example : dekker? touching scalar = some out := by decide +kernel
example : fused? touching scalar = some out := by decide +kernel
example : Integration.Packed.Linear.scale? .strong touching scalar = none := by decide +kernel
example : valid ops bands .normal out = true := by decide +kernel
example : valid ops bands .strong out = false := by decide +kernel

-- Reducing that scalar by one leaves only 52 occupied bits.
private def short : Binary64 := 9007199254740986
private def shortOut : List Binary64 := [-0.15625, -5770237022568444]
example : dekker? touching short = some shortOut := by decide +kernel
example : Shape ops bands .nonadjacent shortOut :=
  nonadjacent_of_short (xs := touching) (a := short) split_backend fast_ordered
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Either zero sign after a nonzero carry can fail the raw magnitude guard.
example : scaleRaw? ops fastCore? [1, 0] 1 = none := by decide +kernel
example : scaleRaw? fusedOps fastCore? [1, -0] 1 = none := by decide +kernel
example : fused? (withoutZeros [0, 1, -0, -2]) 1 = some [-1] := by decide +kernel
example : dekker? [1, -2] (-0) = some [] := by decide +kernel
example : fused? [1, -2] (-0) = some [] := by decide +kernel

private def minSub : Binary64 := ⟨1#_⟩
private def infinity : Binary64 := ⟨0x7ff0000000000000#_⟩
example : fused? [minSub, 1] 1 = some [minSub, 1] := by decide +kernel
example : fused? [minSub, 1] 0.5 = none := by decide +kernel
example : dekker? [minSub, 1] 1 = none := by decide +kernel
example : fused? [1, 1] 1 = none := by decide +kernel
example : dekker? [] infinity = none := by decide +kernel
example : fused? [] 1 = some [] := by decide +kernel

end Silmaril.Numeric.Expansion.Linear.Scale
