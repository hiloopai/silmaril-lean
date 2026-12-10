module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Expansion
public import Silmaril.Numeric.Expansion.Integration.Packed.Defs

/-! # Three-stage predicates on packed binary64 points -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Geometry

open Ieee754

/-- Both modes use guarded TwoSum. The residual of a product uses either
Dekker splitting or an explicitly fused multiply-add. -/
inductive Products where
  | split
  | fused
  deriving DecidableEq, Repr

def backend64 (mode : Products) : Backend .binary64 Binary64 where
  ops := match mode with
    | .split => Integration.Packed.ops
    | .fused => Integration.Packed.fusedOps
  neg := Neg.neg
  encode x := if Filter.Finite x then some x else none

/-- Check emptiness and read the leading sign bit. No final sum or band scan. -/
def refine64? (mode : Products) (q : Packed .binary64) : Option Ordering :=
  (expansion? (backend64 mode) q).map Integration.Packed.sign

/-- Common-scale filter, partial binary64 expansion, then exact least-quantum grid. -/
def decide64 (q : Packed .binary64) (mode : Products := .split) : Option Predicate.Answer :=
  decideWith (refine64? mode) q

end Silmaril.Numeric.Expansion.Geometry
