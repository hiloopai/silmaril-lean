module

public import Silmaril.Formats.Parser.Event.Thms

/-!
# A lenient single-record fold

A present payload is supported. The emitter always writes an end marker.
The reader also accepts an implicit end at EOF. An absent payload has no
valid representation. These are structural events with no wire encoding.
-/

@[expose] public section

namespace Silmaril.Formats.Parser.Event.Examples

inductive Mark where
  | payload (n : Nat)
  | stop
  deriving DecidableEq

def record : Codec Mark (Option Nat) where
  emit
    | none => []
    | some n => [.payload n, .stop]
  decode
    | [.payload n] | [.payload n, .stop] => some (some n)
    | _ => none

def supported (a : Option Nat) : Prop := a ≠ none

theorem roundTrips : record.RoundTrips supported := by
  intro a h
  cases a <;> simp_all [record, supported]

theorem sound : record.Sound supported := by
  intro es a h
  simp only [record] at h
  split at h <;> cases h <;> simp [supported]

example (n : Nat) : record.normalize? [.payload n] = some [.payload n, .stop] := rfl

example (n : Nat) : record.Accepted [.payload n] ∧ ¬record.Canonical supported [.payload n] :=
  ⟨⟨some n, rfl⟩, fun h => by
    have := (Codec.normalize?_fixed_iff roundTrips sound).mpr h
    simp [Codec.normalize?, record] at this⟩

example : record.decode [] = none := rfl
example : record.decode [.payload 1, .stop, .payload 2] = none := rfl

end Silmaril.Formats.Parser.Event.Examples
