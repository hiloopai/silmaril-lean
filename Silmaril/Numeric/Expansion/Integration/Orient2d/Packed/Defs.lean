module

public import Silmaril.Numeric.Expansion.Integration.Orient2d.Defs
public import Silmaril.Numeric.Expansion.Integration.Packed.Defs
public import Silmaril.Numeric.Expansion.Predicate.Packed.Defs

/-! # Binary64 orientation with a packed filter and guarded packed expansions -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Orient2d.Packed

open Silmaril.Numeric.Ieee754
open Predicate.Packed (Point64)

/-- Split uses separately rounded operations. Fused uses an explicit FMA correction. -/
inductive ProductMode where
  | split
  | fused
  deriving DecidableEq, Repr

def backend (mode : ProductMode) : Backend .binary64 Binary64 where
  ops := match mode with
    | .split => Integration.Packed.ops
    | .fused => Integration.Packed.fusedOps
  bands := Integration.Packed.bands
  neg := Neg.neg
  read? := some

/-- Both the translated head and the virtual addend of TwoSum must stay finite. -/
def TranslationOK (x c : Binary64) : Prop :=
  Filter.Finite x ∧ Filter.Finite c ∧ Filter.Finite (x + -c) ∧ Filter.Finite (x + -c - x)

/-- The four guarded TwoSum calls validate the words. On success, inspect only
emptiness and the leading sign bit to decide the sign of the expansion. -/
def refine (mode : ProductMode) : Predicate.Refinement .binary64 := fun a b c =>
  (expand? (backend mode) a b c).map fun r => Integration.Packed.sign r.words

/-- Packed rounded filter, then adaptive expansions, then the exact integer grid. -/
def orient2d (mode : ProductMode) (a b c : Point64) : Option Predicate.Answer :=
  Predicate.Packed.orient2dWith (refine mode) a b c

end Silmaril.Numeric.Expansion.Orient2d.Packed
