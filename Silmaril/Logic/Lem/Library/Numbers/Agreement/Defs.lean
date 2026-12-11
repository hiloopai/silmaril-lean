module

public import Silmaril.Logic.Lem.CrossTarget.Defs

/-! # Num primitives with the same interpretation in the two Standard profiles -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Agreement
open Core Elaboration CrossTarget

/-- The root conventions differ. The word comparisons and powers
listed here have an ordinary body at one target. -/
def common : Key → Bool
  | ["Num", name] => !["realSqrt", "int32Greater", "int32GreaterEqual", "int32Pow",
                        "int64Greater", "int64GreaterEqual", "int64Pow"].contains name
  | _ => false

def retained {D} (ops : List (Op D)) := ops.filter (fun e => common e.key)

variable {t : Surface.Target} {ss : Sources} {tt : Sources}

def installs (k : Key) : Job → Bool
  | .install s ⟨_, .spec x none _⟩ p => decide (s.key x.val = k ∧ p = {values := [x.val]})
  | _ => false

def provided (b : Standard.Linked t ss) (k : Key) : Bool := (jobs b).any (installs k)

/-- No assumptions on denotations. Require actual installations and
catalogue lookups in the two independently linked developments. -/
def admitted (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle tt) (k : Key) : Bool :=
  common k && provided hol k && provided isa k &&
    (Scalar.externals.any (fun e => e.key == k) ||
      ((hol.prepared.numbers.lookup k).isSome && (isa.prepared.numbers.lookup k).isSome))

abbrev fragment (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle tt) :=
  dependencies (world hol) (world isa) (fun k => admitted hol isa k = true)

/-- Check the HOL4 installation and the Isabelle type-only entry at
the original Num_extra key. This inspects jobs and types only. -/
def holOnly {manual} (d : Linked ss manual) (k : Key) : Bool :=
  match d.hol.prepared.numbers.lookup k with
  | none => false
  | some e => provided d.hol k && decide (Sites.unavailable .isabelle k = some e.ty ∧
      (k, ⟨[], e.ty⟩) ∈ d.isa.development.exports.unavailable)

end Silmaril.Logic.Lem.Library.Numbers.Agreement
