module

public import Silmaril.Formats.JsonSchema.Load.Defs

/-! Proofs for `Silmaril.Formats.JsonSchema.Load.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema.Load

open Silmaril.Formats Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Load

theorem loadWith_closed {o : Options} {base : String} {externals : List (String × Json)}
    {v : Json} {doc : Document} (h : loadWith o base externals v = .ok doc) :
    doc.closed = true := by
  unfold loadWith at h
  cases hp : loadParts o base externals v with
  | error e => simp [hp, Except.bind] at h
  | ok p =>
    simp only [hp, Except.bind, closedDocument] at h
    split at h
    · cases h; assumption
    · cases h

theorem loadJson_closed {o : Options} {v : Json} {doc : Document} (h : loadJson o v = .ok doc) :
    doc.closed = true := loadWith_closed h

theorem validateJsonText_sound {o : Options} {regex : String → String → Option Bool} {fuel : Nat}
    {s i : Bytes} {r : Outcome} (h : validateJsonText o regex fuel s i = .outcome r) :
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧
      Outcome.ofOption (Annotation.validateA (Dialect.json regex) doc fuel v) = r := by
  unfold validateJsonText at h
  split at h
  · cases h
  · rename_i doc hdoc
    split at h
    · cases h
    · rename_i v hv
      unfold checkJson check at h
      split at h
      · cases h
      · cases h; exact ⟨doc, v, hdoc, hv, rfl⟩

theorem validateJsonText_valid {o : Options} {regex : String → String → Option Bool} {fuel : Nat}
    {s i : Bytes} (h : validateJsonText o regex fuel s i = .outcome .valid) :
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧ Annotation.ValidA (Dialect.json regex) doc v := by
  obtain ⟨doc, v, hd, hv, hr⟩ := validateJsonText_sound h
  refine ⟨doc, v, hd, hv, fuel, ?_⟩
  unfold Annotation.validateA at hr
  revert hr; cases (Annotation.evalA (Dialect.json regex) doc fuel doc.root v).1 with
  | none => intro hr; cases hr
  | some b => cases b <;> intro hr <;> first | rfl | cases hr

theorem validateJsonText_invalid {o : Options} {regex : String → String → Option Bool}
    {fuel : Nat} {s i : Bytes} (h : validateJsonText o regex fuel s i = .outcome .invalid) :
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧
      Annotation.InvalidA (Dialect.json regex) doc v := by
  obtain ⟨doc, v, hd, hv, hr⟩ := validateJsonText_sound h
  refine ⟨doc, v, hd, hv, fuel, ?_⟩
  unfold Annotation.validateA at hr
  revert hr; cases (Annotation.evalA (Dialect.json regex) doc fuel doc.root v).1 with
  | none => intro hr; cases hr
  | some b => cases b <;> intro hr <;> first | rfl | cases hr

end Silmaril.Proofs.Formats.JsonSchema.Load
