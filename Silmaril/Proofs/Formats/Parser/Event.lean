module

public import Silmaril.Formats.Parser.Event.Defs

public section

namespace Silmaril.Proofs.Formats.Parser.Event

open Silmaril.Formats.Parser.Event

universe u v
variable {E : Type u} {A : Type v} {c : Codec E A} {P : A → Prop} {es : List E}

theorem decode_canonical (rt : c.RoundTrips P) (h : c.Canonical P es) (a : A) :
    c.decode es = some a ↔ P a ∧ c.emit a = es := by
  obtain ⟨b, hb, rfl⟩ := h
  constructor
  · rw [rt b hb]
    intro eq
    cases Option.some.inj eq
    exact ⟨hb, rfl⟩
  · rintro ⟨ha, he⟩
    rw [← he, rt a ha]

theorem strict_iff (rt : c.RoundTrips P) (sound : c.Sound P) :
    c.Strict ↔ ∀ es, c.Accepted es → c.Canonical P es := by
  constructor
  · rintro strict es ⟨a, ha⟩
    exact ⟨a, sound es a ha, strict es a ha⟩
  · intro h es a ha
    exact ((decode_canonical rt (h es ⟨a, ha⟩) a).mp ha).2

theorem normalize?_fixed_iff (rt : c.RoundTrips P) (sound : c.Sound P) :
    c.normalize? es = some es ↔ c.Canonical P es := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a, sound es a ha, he⟩
  · rintro ⟨a, ha, rfl⟩
    simp [Codec.normalize?, rt a ha]

end Silmaril.Proofs.Formats.Parser.Event
