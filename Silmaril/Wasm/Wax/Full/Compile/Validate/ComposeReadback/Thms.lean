module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Compose.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Names.Thms

public section

/-! # Decode-then-check on the writer's own bytes

This composes T5's `decodeCheck` with the decoder lane's module readback,
`Binary.Decode.decodeModule_outputBytes` (#7955). No readback is re-proved here.

For an output that has no metadata, writes every import alone, and whose payload
satisfies `Fits.module`, the following holds of the writer's bytes. They decode, and
`decodeCheck` validates exactly the original payload with its type names erased
(`Norm.recType`). The decoded metadata is empty.

Two things are not covered:

* **Outputs with metadata.** This theorem does not cover them. Their hint part is
  `metadataReadback` (`Validate/MetadataJoin`), proved from the decoder's module theorem
  `decodeModule_outputBytes_code`.
* **Name independence** is proved (`Names.Thms`, `checkModule_eraseTypes`), and the
  decoder's normalization `Norm.recType` is exactly the validator's `eraseRec`
  (`norm_recType_eq`). So `decodeCheck_outputBytes_payload` states the direct
  equality: the writer's bytes get the verdict of the **original** payload.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target Binary.Decode

theorem decodeCheck_outputBytes (o : Output) (hf : Fits.module o.payload)
    (hmd : o.metadata = {}) (hg : o.encoding.importGroups = []) {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) (cd : Bool) :
    ∃ r, decodeCheck b cd = .ok r ∧
      r.validity = checkModule { o.payload with types := o.payload.types.map Norm.recType } cd ∧
      r.decoded.output.metadata = {} := by
  obtain ⟨d, hd, hp, hm, -⟩ := decodeModule_outputBytes o hf hmd hg hb
  exact ⟨checkDecoded d cd, by rw [decodeCheck_eq, hd]; rfl, by rw [checkDecoded_validity, hp], hm⟩

/-- The decoder's normalization of type sections is the validator's name erasure. -/
theorem norm_recType_eq : Norm.recType = eraseRec := by
  funext t; rfl

/-- **Round-trip verdict.** On the profile of `decodeModule_outputBytes`, the validity
verdict on the writer's bytes is the verdict on the original payload. -/
theorem decodeCheck_outputBytes_payload (o : Output) (hf : Fits.module o.payload)
    (hmd : o.metadata = {}) (hg : o.encoding.importGroups = []) {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) (cd : Bool) :
    ∃ r, decodeCheck b cd = .ok r ∧ r.validity = checkModule o.payload cd ∧
      r.decoded.output.metadata = {} := by
  obtain ⟨r, hr, hv, hm⟩ := decodeCheck_outputBytes o hf hmd hg hb cd
  refine ⟨r, hr, ?_, hm⟩
  rw [hv, norm_recType_eq]
  exact (checkModule_eraseTypes o.payload cd :)

end Silmaril.Wasm.Wax.Full.Validate
