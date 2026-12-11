module

import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Iteration
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Thms
import all Silmaril.Logic.Lem.Recursion.Iteration.Sets.Defs
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Compare the original Set and Set_extra recursive equations -/

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.IterationTests
open Core Elaboration Recursion.Iteration
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

private def h : Standard.Linked .hol Sets.sources := Sets.project false
private def i : Standard.Linked .isabelle Sets.sources := Sets.project true
private def b : Linked Sets.sources := ⟨h, i, (Shallow.success (compare h i) (by lem_rfl)).val.down⟩
private theorem run : linkSources Sets.sources (profile := Standard.mathematical) = .ok b :=
  (linkSources_iff b (profile := Standard.mathematical)).mpr ⟨Sets.linked_ok false, Sets.linked_ok true⟩
private theorem layouts : b.hol.prepared.layouts = b.isa.prepared.layouts := by lem_rfl
attribute [local irreducible] b
private theorem types : (world b.hol).types = (world b.isa).types := b.types_eq run layouts

private def pair? (o : Library.Collections.Op) : Option (Compound.Registered (world b.hol) (world b.isa) o.slot.key) :=
  Scheduled.collection? (.standard b.hol) (.standard b.isa) b.hol.prepared b.isa.prepared
    (SpecPolicy.standard _) (SpecPolicy.standard _)
    (Standard.prepare_profile (Standard.linkSources_prepared (runs run).1)).1
    (Standard.prepare_profile (Standard.linkSources_prepared (runs run).2)).1
    (b.preparation run layouts).1 (b.preparation run layouts).2 o

private def sub := (pair? .subset).get (by lem_rfl)
private def uni := (pair? .union).get (by lem_rfl)
example : (pair? .insert).isNone := by lem_rfl

private def check (k : Recursion.Iteration.Kind) (both := true) :=
  iteration? b.hol.development.files.extension b.isa.development.files.extension
    (if both then [sub.val, uni.val] else [sub.val]) types k (Sets.key k) .bool Sets.state 1
    [["Set","isSubsetOf"],["Set","union"]]

private theorem bounded : (check .bounded).isSome := by lem_rfl
private theorem unbounded : (check .unbounded).isSome := by lem_rfl
private theorem missing : (check .unbounded false).isNone := by lem_rfl

example : (retained? (Sets.key .bounded) .bool Sets.state b.hol.development.files.extension).isSome := by lem_rfl
example : (retained? (Sets.key .unbounded) .bool Sets.state b.hol.development.files.extension).isNone := by lem_rfl
example : (retainedFor? .unbounded (Sets.key .unbounded) .nat Sets.state b.hol.development.files.extension).isNone := by lem_rfl

run_elab do
  for name in [``bounded, ``unbounded, ``missing, ``iteration_eq, ``implements_iff, ``iteration?,
      ``Scheduled.collection?, ``Scheduled.size?, ``SpecPolicy.unfoldr, ``SpecPolicy.ordered,
      ``InstalledFor.transport, ``Primitives.boundedLaw] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end
end Silmaril.Logic.Lem.CrossTarget.Scheduled.IterationTests
