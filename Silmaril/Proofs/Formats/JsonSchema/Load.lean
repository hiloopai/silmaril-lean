module

public import Silmaril.Formats.JsonSchema.Load.Defs

/-! Proofs for `Silmaril.Formats.JsonSchema.Load.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema.Load

open Silmaril.Formats Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Load

theorem loadJson_closed {o : Options} {v : Json} {doc : Document} (h : loadJson o v = .ok doc) :
    doc.closed = true := by
  unfold loadJson at h
  split at h
  · cases h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h

theorem validateJsonText_sound {o : Options} {regex : String → String → Option Bool} {fuel : Nat}
    {s i : Bytes} {r : Outcome} (h : validateJsonText o regex fuel s i = .outcome r) :
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧
      Outcome.ofOption (validate (Dialect.json regex) doc fuel v) = r := by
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
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧ Valid (Dialect.json regex) doc v := by
  obtain ⟨doc, v, hd, hv, hr⟩ := validateJsonText_sound h
  refine ⟨doc, v, hd, hv, fuel, ?_⟩
  unfold validate at hr
  revert hr; cases eval (Dialect.json regex) doc fuel doc.root v with
  | none => intro hr; cases hr
  | some b => cases b <;> intro hr <;> first | rfl | cases hr

theorem validateJsonText_invalid {o : Options} {regex : String → String → Option Bool}
    {fuel : Nat} {s i : Bytes} (h : validateJsonText o regex fuel s i = .outcome .invalid) :
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧
      Invalid (Dialect.json regex) doc v := by
  obtain ⟨doc, v, hd, hv, hr⟩ := validateJsonText_sound h
  refine ⟨doc, v, hd, hv, fuel, ?_⟩
  unfold validate at hr
  revert hr; cases eval (Dialect.json regex) doc fuel doc.root v with
  | none => intro hr; cases hr
  | some b => cases b <;> intro hr <;> first | rfl | cases hr

end Silmaril.Proofs.Formats.JsonSchema.Load
