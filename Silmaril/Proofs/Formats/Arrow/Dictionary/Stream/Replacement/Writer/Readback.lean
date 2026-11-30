module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Replacement.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream (DictionaryValues referenceExpand)
open Silmaril.Formats.Arrow.Dictionary.Stream.Replacement (Event Trace read)
open Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer

private theorem interpret_reference {generation ordinal : Nat} {dictionary : Array (Option String)}
    {steps : List Step} {events : List Event}
    (observed : Stream.Replacement.Writer.Internal.interpret generation dictionary ordinal steps = .ok events) :
    reference generation dictionary.toList steps = some events := by
  induction steps generalizing generation dictionary ordinal events with
  | nil => simpa [Stream.Replacement.Writer.Internal.interpret, reference] using observed
  | cons step rest ih =>
    cases step with
    | dictionary update entries =>
      cases tail : Stream.Replacement.Writer.Internal.interpret (update.generation generation)
          (update.apply dictionary entries) (ordinal + 1) rest with
      | error cause =>
        simp [Stream.Replacement.Writer.Internal.interpret, tail, Bind.bind, Except.bind] at observed
      | ok suffix =>
        simp [Stream.Replacement.Writer.Internal.interpret, tail, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at observed
        subst events
        have next := ih tail
        rw [update.apply_toList] at next
        simp [reference, referenceStep, Bind.bind, Option.bind, Pure.pure, next]
    | record indices =>
      cases checked : Stream.Internal.expandFrom dictionary indices 0 with
      | error cause =>
        simp [Stream.Replacement.Writer.Internal.interpret, checked, Except.mapError, Bind.bind, Except.bind]
          at observed
      | ok values =>
        cases tail : Stream.Replacement.Writer.Internal.interpret generation dictionary (ordinal + 1) rest with
        | error cause =>
          simp [Stream.Replacement.Writer.Internal.interpret, checked, tail, Except.mapError, Bind.bind, Except.bind]
            at observed
        | ok suffix =>
          simp [Stream.Replacement.Writer.Internal.interpret, checked, tail, Except.mapError, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at observed
          subst events
          rw [← Array.toArray_toList (xs := dictionary)] at checked
          have expanded : referenceExpand dictionary.toList indices = some values := by
            simpa [checked, Except.toOption] using (Stream.expand_reference dictionary.toList indices 0).symm
          simp [reference, referenceStep, expanded, ih tail, Bind.bind, Option.bind, Pure.pure]

theorem emit_roundtrip {limits : Stream.Replacement.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ events, reference 0 input.base input.steps = some events ∧
      read limits wire = .ok ⟨input.field, some input.base, events, .eos (wire.len - 8)⟩ := by
  cases checked : Stream.Replacement.Writer.Internal.emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨events, interpreted, readback⟩ := result.property
    exact ⟨events, by simpa only [List.toList_toArray] using interpret_reference interpreted, readback⟩

private theorem reference_prefix {generation : Nat} {dictionary : DictionaryValues}
    {firstSteps suffix : List Step} {earlier later : List Event}
    (short : reference generation dictionary firstSteps = some earlier)
    (long : reference generation dictionary (firstSteps ++ suffix) = some later) :
    ∃ extra, later = earlier ++ extra := by
  induction firstSteps generalizing generation dictionary earlier later with
  | nil =>
    simp [reference] at short
    subst earlier
    exact ⟨later, rfl⟩
  | cons step rest ih =>
    simp only [List.cons_append, reference] at short long
    cases next : referenceStep generation dictionary step with
    | none => simp [next, Bind.bind, Option.bind] at short
    | some triple =>
      obtain ⟨event, nextGeneration, nextDictionary⟩ := triple
      cases early : reference nextGeneration nextDictionary rest with
      | none => simp [next, early, Bind.bind, Option.bind] at short
      | some earlyEvents =>
        cases late : reference nextGeneration nextDictionary (rest ++ suffix) with
        | none => simp [next, late, Bind.bind, Option.bind] at long
        | some lateEvents =>
          simp [next, early, Bind.bind, Option.bind, Pure.pure] at short
          simp [next, late, Bind.bind, Option.bind, Pure.pure] at long
          subst earlier later
          obtain ⟨extra, appended⟩ := ih early late
          exact ⟨extra, by simp [appended]⟩

theorem emit_prefix {limits : Stream.Replacement.Limits} {input : Input} {suffix : List Step}
    {earlyWire lateWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok lateWire) :
    ∃ early late : Trace, read limits earlyWire = .ok early ∧ read limits lateWire = .ok late ∧
      ∃ extra, late.events = early.events ++ extra := by
  obtain ⟨earlier, earlyRef, earlyRead⟩ := emit_roundtrip short
  obtain ⟨later, lateRef, lateRead⟩ := emit_roundtrip long
  exact ⟨_, _, earlyRead, lateRead, reference_prefix earlyRef lateRef⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Replacement.Writer
