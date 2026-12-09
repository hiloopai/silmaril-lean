module

public import Silmaril.Formats.Parser.Event.Defs
import Silmaril.Proofs.Formats.Parser.Event

/-! # Round trips, strict acceptance and normalization -/

public section

namespace Silmaril.Formats.Parser.Event.Codec

universe u v
variable {E : Type u} {A : Type v} {c : Codec E A} {P : A → Prop}
  {a b : A} {es ns : List E}

theorem emit_inj (rt : c.RoundTrips P) (ha : P a) (hb : P b) (he : c.emit a = c.emit b) :
    a = b :=
  Option.some.inj ((rt a ha).symm.trans ((congrArg c.decode he).trans (rt b hb)))

theorem canonical_accepted (rt : c.RoundTrips P) (h : c.Canonical P es) :
    c.Accepted es := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, rt a ha⟩

/-- On the canonical subset, the decoder graph is exactly the inverse emitter
graph. No global soundness or strictness assumption is needed. -/
theorem decode_canonical (rt : c.RoundTrips P) (h : c.Canonical P es) (a : A) :
    c.decode es = some a ↔ P a ∧ c.emit a = es :=
  Proofs.Formats.Parser.Event.decode_canonical rt h a

/-- The extra law needed to identify all accepted streams with the image. -/
theorem strict_iff (rt : c.RoundTrips P) (sound : c.Sound P) :
    c.Strict ↔ ∀ es, c.Accepted es → c.Canonical P es :=
  Proofs.Formats.Parser.Event.strict_iff rt sound

theorem recognizes_canonical (rt : c.RoundTrips P) (sound : c.Sound P) (strict : c.Strict) :
    c.Recognizes (c.Canonical P) :=
  fun es => ⟨(strict_iff rt sound).mp strict es, canonical_accepted rt⟩

/-- Successful normalization chooses a canonical representative with the same AST. -/
theorem normalize?_spec (rt : c.RoundTrips P) (sound : c.Sound P)
    (h : c.normalize? es = some ns) :
    c.Canonical P ns ∧ c.decode ns = c.decode es := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨⟨a, sound es a ha, rfl⟩, (rt a (sound es a ha)).trans ha.symm⟩

theorem normalize?_fixed_iff (rt : c.RoundTrips P) (sound : c.Sound P) :
    c.normalize? es = some es ↔ c.Canonical P es :=
  Proofs.Formats.Parser.Event.normalize?_fixed_iff rt sound

theorem normalize?_idempotent (rt : c.RoundTrips P) (sound : c.Sound P)
    (h : c.normalize? es = some ns) : c.normalize? ns = some ns :=
  (normalize?_fixed_iff rt sound).mpr (normalize?_spec rt sound h).1

end Silmaril.Formats.Parser.Event.Codec
