module

import Silmaril.Logic.Lem.Directives.Readback.Provenance.Grounded
import Silmaril.Logic.Lem.Directives.Readback.Provenance.Observed
import all Init.Data.String.Modify
import all Init.Data.Repr
meta import Lean.Util.CollectAxioms

/-! # Rejection checks on the Maybe signature and its ground instances -/

namespace Silmaril.Logic.Lem.Directives.Readback.Provenance.Tests
open Core Standard.VerifiedTargets.Emitted
set_option maxRecDepth 16384

private abbrev p := Maybe.profile .hol
private abbrev I := Options.table false
private abbrev J := Options.table true

private def change (i j : Nat) (text : String) :=
  p.fields.modify i (fun row => row.set j text)

-- The same spelling and type from a different theory fails. Also
-- change just the declaration variable, keeping the instance intact.
private theorem rejectRows :
    ¬p.valid (change 0 4 "Other") ∧ ¬p.valid (change 0 6 "2") ∧
    ¬p.valid (change 1 0 "isabelle") ∧ ¬p.valid (change 1 1 "Other") ∧
    ¬p.valid (change 1 3 "JUST") ∧ ¬p.valid (change 1 4 "Other") ∧
    ¬p.valid (change 1 7 "nat") ∧ ¬p.valid (change 1 13 "1") := by decide +kernel

-- Distinguish two instances of the same constant and a same-typed
-- fabricated import from the original table entry.
private def shadow : ImportsTable Options.fragment := { I with
  name := fun r => if Ground.op r.sym = .present then ["Other", "SOME"] else I.name r }

private theorem rejectTables :
    p.total I ∧ (Maybe.profile .isabelle).total J ∧ ¬p.total shadow ∧
    ¬p.total {I with instances := Options.ref .ne :: I.instances} ∧
    ¬p.total {I with instances := Options.ref .eq :: I.instances} ∧
    ¬p.seen ((I.instances.map I.key).erase (I.key (Options.ref .eq))) := by decide +kernel

private def duplicate : Profile .hol Options.Schemas.fragment := {p with terms := p.terms ++ p.terms}

private theorem rejectTokens :
    ¬duplicate.valid duplicate.fields ∧
    (duplicate.names.term .hol "SOME" (Options.ref .present).type).isNone ∧
    (p.names.term .isabelle "SOME" (Options.ref .present).type).isNone ∧
    (p.names.term .hol "SOME" (Options.ref .absent).type).isNone ∧
    (p.names.ty .isabelle "option").isNone := by decide +kernel

-- Replace the visible identity function by a Boolean-only impostor.
-- A ground-only lookup accepts it. Checking the full declaration fails.
variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (h : O HOL4.FromLem.Datatype.Maybe.head = none)

private def impostor : HOL4.Signature (HOL4.FromLem.Datatype.Maybe.pin B h).ops where
  lookup k := if k = ⟨"combin", "I"⟩ then some ⟨0, .arr .bool .bool, fun i => i.elim0⟩
    else (Maybe.signature B h).lookup k
  external k _ ok := by split at ok; subst k; decide; exact (Maybe.signature B h).external _ _ ok

private theorem rejectScheme :
    Options.declared (Maybe.library B h) (impostor B h) ∧
    ¬p.declared (Maybe.library B h) (impostor B h) Maybe.logic := by
  exact ⟨rfl, of_decide_eq_false rfl⟩

run_elab do
  for name in [``Profile.instantiated, ``Batch.unique_query, ``Carrier.visible, ``Batch.carrier, ``Batch.replacement, ``Batch.origin_iff, ``Batch.repeated,
      ``Batch.placed, ``Batch.agrees, ``Batch.value, ``Visible.identify, ``Batch.instance_eq, ``Maybe.available, ``Maybe.Certificate.exact,
      ``Maybe.Certificate.classify, ``Maybe.Certificate.aligned, ``Maybe.Certificate.equations, ``Maybe.Certificate.schema,
      ``Maybe.Certificate.value, ``Maybe.Certificate.hol4, ``Maybe.Certificate.isabelle, ``uses_fields,
      ``rejectRows, ``rejectTables, ``rejectTokens, ``rejectScheme] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"

end Silmaril.Logic.Lem.Directives.Readback.Provenance.Tests
