module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Defs
public import Silmaril.Semantics.CallDominance.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Dominance

open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.CallDominance (restrict withRoot)
open Silmaril.X86.MemEvent (Event)

/-- Project the internal wires of the existing checked link witness on its flat inventory.
The residual `datetimeError` import belongs to the flat boundary. -/
def internalCall (slot : Nat) (tailEffects : List Event) : FunctionId → FunctionId → Prop :=
  let flat := (link slot tailEffects).flatten
  restrict (fun src dst => ∃ site, flat.Allows src (.internal site dst)) (· ∈ flat.members)

/-- The scoped policy admits only the caller at the admitted CALL cut.
`none` is the synthetic root. -/
def edge (slot : Nat) (tailEffects : List Event) : Option FunctionId → Option FunctionId → Prop :=
  withRoot (internalCall slot tailEffects) (· = caller)

/-- Also admit independent entrances through retained ambient exports.
The internal relation uses the same link witness as `edge`. -/
def edgeWithExports (slot : Nat) (tailEffects : List Event) :
    Option FunctionId → Option FunctionId → Prop :=
  withRoot (internalCall slot tailEffects) fun dst =>
    dst = caller ∨ ∃ o ∈ (link slot tailEffects).flatten.exports,
      o.cut.fromSite = none ∧ o.cut.target = dst

/-- Parent links for the caller-only entrance policy. -/
def parent : Option FunctionId → Option (Option FunctionId)
  | none => none
  | some f =>
    if f = caller then some none else if f = leaf then some (some caller) else none

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Dominance
