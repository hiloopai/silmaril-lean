module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Delta.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream (DictionaryValues Indices referenceExpand)
open Silmaril.Formats.Arrow.Dictionary.Stream.Delta (Event Trace read)
open Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer

private theorem interpret_reference {dictionary : Array (Option String)} {ordinal : Nat}
    {steps : List Step} {events : List Event}
    (observed : Stream.Delta.Writer.Internal.interpret dictionary ordinal steps = .ok events) :
    reference dictionary.toList steps = some events := by
  induction steps generalizing dictionary ordinal events with
  | nil => simpa [Stream.Delta.Writer.Internal.interpret, reference] using observed
  | cons step rest ih =>
    cases step with
    | append added =>
      cases tail : Stream.Delta.Writer.Internal.interpret (dictionary ++ added) (ordinal + 1) rest with
      | error cause =>
        simp [Stream.Delta.Writer.Internal.interpret, tail, Bind.bind, Except.bind] at observed
      | ok suffix =>
        simp [Stream.Delta.Writer.Internal.interpret, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at observed
        subst events
        have referenceTail : reference (dictionary.toList ++ added) rest = some suffix := by
          simpa only [Array.toList_appendList] using ih tail
        simp [reference, referenceStep, Bind.bind, Option.bind, Pure.pure, referenceTail]
    | record indices =>
      cases checked : Stream.Internal.expandFrom dictionary indices 0 with
      | error cause =>
        simp [Stream.Delta.Writer.Internal.interpret, checked, Except.mapError, Bind.bind, Except.bind] at observed
      | ok values =>
        cases tail : Stream.Delta.Writer.Internal.interpret dictionary (ordinal + 1) rest with
        | error cause =>
          simp [Stream.Delta.Writer.Internal.interpret, checked, tail, Except.mapError, Bind.bind, Except.bind]
            at observed
        | ok suffix =>
          simp [Stream.Delta.Writer.Internal.interpret, checked, tail, Except.mapError, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at observed
          subst events
          rw [← Array.toArray_toList (xs := dictionary)] at checked
          have expanded : referenceExpand dictionary.toList indices = some values := by
            simpa [checked, Except.toOption] using (Stream.expand_reference dictionary.toList indices 0).symm
          simp [reference, referenceStep, expanded, ih tail, Bind.bind, Option.bind, Pure.pure]

theorem emit_roundtrip {limits : Stream.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ events, reference input.base input.steps = some events ∧
      read limits wire = .ok ⟨input.field, some input.base, events, .eos (wire.len - 8)⟩ := by
  cases checked : Stream.Delta.Writer.Internal.emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨events, trace, interpreted, readback, field, base, ordered, eos⟩ := result.property
    refine ⟨events, by simpa only [List.toList_toArray] using interpret_reference interpreted, ?_⟩
    cases trace
    simp_all

private theorem reference_prefix {dictionary : DictionaryValues} {firstSteps suffix : List Step}
    {earlier later : List Event}
    (short : reference dictionary firstSteps = some earlier)
    (long : reference dictionary (firstSteps ++ suffix) = some later) :
    ∃ extra, later = earlier ++ extra := by
  induction firstSteps generalizing dictionary earlier later with
  | nil =>
    simp [reference] at short
    subst earlier
    exact ⟨later, rfl⟩
  | cons step rest ih =>
    simp only [List.cons_append, reference] at short long
    cases next : referenceStep dictionary step with
    | none => simp [next, Bind.bind, Option.bind] at short
    | some pair =>
      obtain ⟨event, dictionary⟩ := pair
      cases early : reference dictionary rest with
      | none => simp [next, early, Bind.bind, Option.bind] at short
      | some earlyEvents =>
        cases late : reference dictionary (rest ++ suffix) with
        | none => simp [next, late, Bind.bind, Option.bind] at long
        | some lateEvents =>
          simp [next, early, Bind.bind, Option.bind, Pure.pure] at short
          simp [next, late, Bind.bind, Option.bind, Pure.pure] at long
          subst earlier later
          obtain ⟨extra, appended⟩ := ih early late
          exact ⟨extra, by simp [appended]⟩

theorem emit_prefix {limits : Stream.Delta.Limits} {input : Input} {suffix : List Step}
    {earlyWire lateWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok lateWire) :
    ∃ early late : Trace, read limits earlyWire = .ok early ∧ read limits lateWire = .ok late ∧
      ∃ extra, late.events = early.events ++ extra := by
  obtain ⟨earlier, earlyRef, earlyRead⟩ := emit_roundtrip short
  obtain ⟨later, lateRef, lateRead⟩ := emit_roundtrip long
  exact ⟨_, _, earlyRead, lateRead, reference_prefix earlyRef lateRef⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Delta.Writer
