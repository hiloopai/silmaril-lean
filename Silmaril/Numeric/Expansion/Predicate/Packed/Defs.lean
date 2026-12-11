module

public import Silmaril.Numeric.Expansion.Predicate.Defs
public import Silmaril.Numeric.Expansion.Filter.Packed.Defs

/-! # Adaptive orientation with a binary64 nearest-even first filter -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Predicate.Packed

open Silmaril.Numeric.Ieee754 Filter.Packed

abbrev Point64 := Point .binary64

/-- Shewchuk's ccwerrboundA = (3 + 16u)u for binary64. -/
def ccwerrboundA : Binary64 := ⟨0x3cb8000000000004#_⟩

structure Estimate where
  center : Binary64
  threshold : Binary64
  deriving DecidableEq, Repr

/-- Each primitive rounds separately. All guard failures are inconclusive. -/
def estimate? (a b c : Point64) : Option Estimate := do
  let ax ← sub? a.x c.x
  let by' ← sub? b.y c.y
  let ay ← sub? a.y c.y
  let bx ← sub? b.x c.x
  let left ← mul? ax by'
  let right ← mul? ay bx
  let center ← sub? left right
  let sum ← sumAbs? left right
  let threshold ← mul? ccwerrboundA sum
  return ⟨center, threshold⟩

/-- Strict comparison on packed words. In particular a rounded zero cannot decide a sign. -/
def Estimate.sign? (e : Estimate) : Option Ordering :=
  if (core e.threshold).lessThan (core (magnitude e.center)) then
    some (if e.center.fields.sign then .lt else .gt)
  else none

def filter? (a b c : Point64) : Option Ordering :=
  (estimate? a b c).bind Estimate.sign?

/-- The packed filter is the first stage. A range failure or uncertain sign can be
refined before the exact least-quantum fallback. -/
def orient2dWith (refine : Refinement .binary64) (a b c : Point64) : Option Answer :=
  if a.Finite ∧ b.Finite ∧ c.Finite then
    match filter? a b c with
    | some s => some ⟨s, .filter⟩
    | none =>
      match refine a b c with
      | some s => some ⟨s, .refinement⟩
      | none => some ⟨gridSign a b c, .exact⟩
  else none

def orient2d (a b c : Point64) : Option Answer :=
  orient2dWith (fun _ _ _ => none) a b c

end Silmaril.Numeric.Expansion.Predicate.Packed
