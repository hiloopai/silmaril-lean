module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Metadata

public section

/-! # Metadata checks: independent of validity, and lossless

* Validity ignores the metadata and the encoding choices
  (`checkOutput_validity_metadata`, `checkOutput_validity_encoding`).
* Accepted metadata survives the ordinal convention of `Target.Walk`/`Target.Join`. Every
  entry's hints attach to its body (`attachHints`). Detaching gives back the hint-free
  body and exactly the same `(ordinal, hint)` pairs (`checkMetadata_lossless`).
* The byte-offset convention of the binary writer and reader (#7691, #7724) is related to
  ordinals by those tracks. Composing that with this theorem is pending: the decoder
  attaches hints by offset and does not expose ordinals yet.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Metadata never changes the validity verdict. -/
theorem checkOutput_validity_metadata (o : Output) (md : Metadata) (cd : Bool) :
    (checkOutput { o with metadata := md } cd).validity = (checkOutput o cd).validity := rfl

/-- Neither do encoding choices. -/
theorem checkOutput_validity_encoding (o : Output) (e : Encoding) (cd : Bool) :
    (checkOutput { o with encoding := e } cd).validity = (checkOutput o cd).validity := rfl

/-- Attaching hints with distinct, in-range ordinals to a hint-free body succeeds, and
detaching recovers the body and exactly those hints. -/
theorem attachHints_lossless (hs : List (Nat × Hints Nat)) (body : List BInstr)
    (hfree : ∀ j ∈ preorderList body, isHinted j = false) (hnd : (hs.map (·.1)).Nodup)
    (hin : ∀ p ∈ hs, p.1 < (preorderList body).length) :
    ∃ b, attachHints hs body = .ok b ∧ (detachHints b).1 = body ∧
      ∀ p, p ∈ (detachHints b).2 ↔ p ∈ hs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.attachHints_lossless hs body hfree hnd hin

theorem checkMetadata_lossless {o : Output} (h : checkMetadata o = .ok ()) :
    ∀ e ∈ o.metadata.code, ∃ c, o.payload.code[e.1]? = some c ∧ ∃ b,
      attachHints e.2.hints c.body = .ok b ∧ (detachHints b).1 = c.body ∧
      ∀ p, p ∈ (detachHints b).2 ↔ p ∈ e.2.hints :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkMetadata_lossless h

end Silmaril.Wasm.Wax.Full.Validate
