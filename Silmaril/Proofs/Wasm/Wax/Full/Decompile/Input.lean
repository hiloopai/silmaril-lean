module

public import Silmaril.Wasm.Wax.Full.Decompile.Input.Defs

@[expose] public section

/-! # Proofs for the decompiler's input stage -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Input

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile.Input

theorem ofModule_ok {m : Module} {v : Valid} (h : ofModule m = .ok v) : v.module = m := by
  unfold ofModule at h
  split at h <;> cases h
  rfl

theorem ofModule_error {m : Module} {e : InputError} (h : ofModule m = .error e) :
    e = .invalid ∧ ¬ Validation.ModuleValid m := by
  unfold ofModule at h
  split at h
  · cases h
  · rename_i hv
    cases h
    refine ⟨rfl, fun hm => ?_⟩
    have := Validation.validate?_isSome_iff.mpr hm
    simp [hv] at this

theorem ofModule_ok_iff {m : Module} : (∃ v, ofModule m = .ok v) ↔ Validation.ModuleValid m := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v.type, ofModule_ok h ▸ v.ok⟩
  · intro hm
    cases h : ofModule m with
    | ok v => exact ⟨v, rfl⟩
    | error e => exact absurd hm (ofModule_error h).2

theorem ofBytes_ok {b : ByteArray} {v : ValidBytes b} (h : ofBytes b = .ok v) :
    Binary.Core.Decode.decodeModule b = .ok v.module := by
  unfold ofBytes at h
  split at h
  · cases h
  · rename_i m hd
    split at h <;> cases h
    exact hd

theorem ofBytes_undecodable_iff {b : ByteArray} {d : String} :
    ofBytes b = .error (.undecodable d) ↔ Binary.Core.Decode.decodeModule b = .error d := by
  unfold ofBytes
  split
  · rename_i d' hd
    simp [hd]
  · rename_i m hd
    simp only [hd, reduceCtorEq, iff_false]
    split <;> simp

theorem ofBytes_invalid_iff {b : ByteArray} :
    ofBytes b = .error .invalid ↔
      ∃ m, Binary.Core.Decode.decodeModule b = .ok m ∧ ¬ Validation.ModuleValid m := by
  unfold ofBytes
  split
  · rename_i d hd
    simp [hd]
  · rename_i m hd
    split
    · rename_i mt hv
      simp only [reduceCtorEq, hd, Except.ok.injEq, exists_eq_left', false_iff, not_not]
      exact ⟨mt, Validation.validate?_sound hv⟩
    · rename_i hv
      simp only [hd, Except.ok.injEq, exists_eq_left', true_iff]
      intro hm
      have := Validation.validate?_isSome_iff.mpr hm
      simp [hv] at this

theorem ofBytes_invalid_encodes {b : ByteArray} (h : ofBytes b = .error .invalid) {m : Module}
    (he : Binary.Core.Encodes b.data.toList m) : ¬ Validation.ModuleValid m := by
  obtain ⟨m', hd, hv⟩ := ofBytes_invalid_iff.mp h
  have he' := Binary.Core.Decode.decodeModule_sound hd
  rwa [Binary.Core.functional he he']

theorem ofBytes_complete {b : ByteArray} {m : Module}
    (hd : Binary.Core.Decode.decodeModule b = .ok m) (hm : Validation.ModuleValid m) :
    ∃ v, ofBytes b = .ok v ∧ v.module = m := by
  cases h : ofBytes b with
  | ok v =>
    refine ⟨v, rfl, ?_⟩
    have := ofBytes_ok h
    rw [hd] at this
    cases this
    rfl
  | error e =>
    cases e with
    | undecodable d =>
      have := ofBytes_undecodable_iff.mp h
      rw [hd] at this
      cases this
    | invalid =>
      obtain ⟨m', hd', hv⟩ := ofBytes_invalid_iff.mp h
      rw [hd] at hd'
      cases hd'
      exact absurd hm hv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Input
