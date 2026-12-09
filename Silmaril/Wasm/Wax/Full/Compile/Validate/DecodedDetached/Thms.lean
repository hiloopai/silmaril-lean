module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.HintFree.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DecodedDetached

public section

/-! # The binary decoder's payload bodies are detached

`HintFree`'s `checkModule_ok_iff_bodyB_detached` assumes that every payload body is a
detached body `(detachHints b).1`. Here that hypothesis is discharged for the production
binary decoder `Binary.Decode.decodeModule`, for every byte string it accepts:

* `decodeBodies_detached`: every code entry `decodeBodies` returns has a detached body.
* `decodeModule_payload_detached`: every body of a decoded payload is `(detachHints b).1`.
* `checkModule_ok_iff_bodyB_of_decode`: the module equivalence for a decoded payload, with
  no hypothesis beyond the decoder's success.

The proof follows the decoder's code loop (`forIn` invariant) and needs no fuel or size
bound; the decoder's definition is unchanged. `Readback`'s `detachHints_hintFree` gives the
same bodies' hint-freedom in its own `HintFree.list` form. `checkTypes` and `checkDecls`
stay executable conditions on the right, as in `HintFree`. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Every code entry `decodeBodies` returns has a detached body.** -/
theorem decodeBodies_detached {a : Binary.Decode.Acc} {t : Binary.Decode.HintTable}
    {r : List Code × List (Nat × CodeMetadata) × List Binary.Decode.Normalized}
    (h : Binary.Decode.decodeBodies a t = .ok r) :
    ∀ c ∈ r.1, ∃ b, c.body = (detachHints b).1 :=
  Proofs.Wasm.Wax.Full.Compile.Validate.DecodedDetached.decodeBodies_detached h

/-- **Every body of a decoded payload is a detached body.** -/
theorem decodeModule_payload_detached {bytes : ByteArray} {d : Binary.Decode.Decoded}
    (h : Binary.Decode.decodeModule bytes = .ok d) :
    ∀ c ∈ d.output.payload.code, ∃ b, c.body = (detachHints b).1 :=
  Proofs.Wasm.Wax.Full.Compile.Validate.DecodedDetached.decodeModule_payload_detached h

/-- **The verdict of a decoded payload, characterized by `BodyB`.** -/
theorem checkModule_ok_iff_bodyB_of_decode {bytes : ByteArray} {d : Binary.Decode.Decoded}
    {cd : Bool} (h : Binary.Decode.decodeModule bytes = .ok d) :
    checkModule d.output.payload cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ d.output.payload.proposals) ∧
      checkTypes d.output.payload.types = .ok () ∧
      checkDecls d.output.payload (moduleCtx d.output.payload cd) = .ok () ∧
      ∀ p ∈ d.output.payload.code.zipIdx, CodeTypedB d.output.payload cd p :=
  checkModule_ok_iff_bodyB_detached (decodeModule_payload_detached h)

end Silmaril.Wasm.Wax.Full.Validate
