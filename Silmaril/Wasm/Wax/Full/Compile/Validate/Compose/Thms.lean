module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Compose.Defs

public section

/-! # Decode-then-check: what each verdict means -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- `decodeCheck` is `checkDecoded` after decoding. -/
theorem decodeCheck_eq (b : ByteArray) (cd : Bool) :
    decodeCheck b cd = (Binary.Decode.decodeModule b).map (checkDecoded · cd) := rfl

theorem checkDecoded_validity (d : Binary.Decode.Decoded) (cd : Bool) :
    (checkDecoded d cd).validity = checkModule d.output.payload cd := rfl

theorem checkDecoded_metadata (d : Binary.Decode.Decoded) (cd : Bool) :
    (checkDecoded d cd).metadata = checkMetadata d.output := rfl

theorem decodeCheck_ok {b : ByteArray} {cd : Bool} {r : Checked}
    (h : decodeCheck b cd = .ok r) :
    ∃ d, Binary.Decode.decodeModule b = .ok d ∧ r = checkDecoded d cd := by
  simp only [decodeCheck_eq] at h
  cases hd : Binary.Decode.decodeModule b with
  | error e => rw [hd] at h; cases h
  | ok d => rw [hd] at h; cases h; exact ⟨d, rfl, rfl⟩

/-- The validity verdict is `checkModule` on the decoded payload, and nothing else. -/
theorem decodeCheck_validity {b : ByteArray} {cd : Bool} {r : Checked}
    (h : decodeCheck b cd = .ok r) : r.validity = checkModule r.decoded.output.payload cd := by
  obtain ⟨d, -, rfl⟩ := decodeCheck_ok h; rfl

/-- The metadata verdict is `checkMetadata` on the decoded output. -/
theorem decodeCheck_metadata {b : ByteArray} {cd : Bool} {r : Checked}
    (h : decodeCheck b cd = .ok r) : r.metadata = checkMetadata r.decoded.output := by
  obtain ⟨d, -, rfl⟩ := decodeCheck_ok h; rfl

/-- Malformed bytes are exactly the decoder's errors. -/
theorem decodeCheck_error_iff {b : ByteArray} {cd : Bool} {e : Binary.Decode.Error} :
    decodeCheck b cd = .error e ↔ Binary.Decode.decodeModule b = .error e := by
  rw [decodeCheck_eq]
  cases Binary.Decode.decodeModule b <;> simp [Except.map]

/-- `decodeValid` accepts exactly the outputs whose payload is valid and whose metadata
is well formed. -/
theorem decodeValid_ok {b : ByteArray} {cd : Bool} {o : Output}
    (h : decodeValid b cd = .ok o) : ∃ d, Binary.Decode.decodeModule b = .ok d ∧
      d.output = o ∧ checkModule o.payload cd = .ok ∧ checkMetadata o = .ok () := by
  simp only [decodeValid] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨d, hd, rfl⟩ := decodeCheck_ok hr
    split at h
    · cases h
      rename_i hv hm
      exact ⟨d, hd, rfl, hv, hm⟩
    all_goals cases h

end Silmaril.Wasm.Wax.Full.Validate
