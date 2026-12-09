module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

@[expose] public section

/-! # Decode, then check: the full-target input pipeline

The composition agreed on #7705 with the decoder track. `decodeCheck bytes` returns one
of two things:

* `.error e`: the bytes are **malformed**, or lie outside the target syntax. The decoder
  reports this with its offset. Validity is not reached.
* `.ok r`: the bytes decode. `r` holds three separate verdicts:
  - `r.decoded`: the decoder's full result, including `layout`, `extras`, `outside` and
    `normalized`;
  - `r.validity`: `checkModule` on the payload, and on nothing else. This is the only
    place validity is decided. It is `ok`, `invalid msg` or `outOfScope msg`;
  - `r.metadata`: `checkMetadata` on the decoded metadata. This is kept separate:
    metadata never affects validity (`Thms`: `decodeCheck_validity`).

The decoder checks structure only: it checks no index ranges, no types and no proposal
gating. So well-formed but invalid inputs reach the validator and get `invalid` here.
`cd` is upstream's `-X custom-descriptors`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The verdicts on a module that decodes. -/
structure Checked where
  decoded : Binary.Decode.Decoded
  validity : ModVerdict
  metadata : Except String Unit

/-- Check an already-decoded module: validity of its payload, and its metadata, separately.
This is for callers that have decoded already, such as the decompiler, the conformance
harness, or readback theorems about `decodeModule (outputBytes o)`. -/
def checkDecoded (d : Binary.Decode.Decoded) (cd : Bool := true) : Checked :=
  { decoded := d, validity := checkModule d.output.payload cd, metadata := checkMetadata d.output }

/-- Decode, then check validity and metadata separately. -/
def decodeCheck (bytes : ByteArray) (cd : Bool := true) :
    Except Binary.Decode.Error Checked :=
  (Binary.Decode.decodeModule bytes).map (checkDecoded · cd)

/-- Accept bytes only if they decode, are valid, and carry well-formed metadata. -/
def decodeValid (bytes : ByteArray) (cd : Bool := true) : Except String Output :=
  match decodeCheck bytes cd with
  | .error e => .error s!"malformed at offset {e.offset}"
  | .ok r => match r.validity, r.metadata with
    | .ok, .ok () => .ok r.decoded.output
    | .invalid msg, _ => .error s!"invalid: {msg}"
    | .outOfScope msg, _ => .error s!"not validated: {msg}"
    | .ok, .error msg => .error s!"metadata: {msg}"

end Silmaril.Wasm.Wax.Full.Validate
