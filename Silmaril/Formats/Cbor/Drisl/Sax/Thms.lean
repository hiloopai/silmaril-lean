module

public import Silmaril.Formats.Cbor.Drisl.Sax.Defs
public import Silmaril.Formats.Cbor.Drisl.Events.Thms
public import Silmaril.Formats.Cbor.Drisl.Model.Thms
import Silmaril.Proofs.Formats.Cbor.Drisl.Sax

/-! Forward conformance on definite CBOR event streams, including rejection. -/

public section

namespace Silmaril.Formats.Cbor.Drisl.Sax

variable {N L : Type} (num : CborCodec N) (cid : CidCodec L)

theorem drisl_rejectsTags : RejectsTags drislCbor := fun _ _ => rfl
theorem i64_rejectsTags : RejectsTags i64Cbor := fun _ _ => rfl
theorem drislI64Floats_rejectsTags : RejectsTags drislI64FloatsCbor := fun _ _ => rfl

/-- Arbitrary chunk boundaries preserve the result, including failure. -/
theorem feed_append (s : State) (es fs : List Cbor.Event) :
    feed num cid s (es ++ fs) = (do
      let (t, a) ← feed num cid s es
      let (u, b) ← feed num cid t fs
      some (u, a ++ b)) :=
  Silmaril.Proofs.Formats.Cbor.Drisl.Sax.feed_append num cid s es fs

/-- No link codec inverse is needed. Link failures and the order of members
are observed exactly as in the tree reader. -/
theorem translate_toEvents (tags : RejectsTags num) (v : Value) :
    translate num cid v.toEvents =
      if canonicalMaps v then (interpretCbor? num cid v).map Events.emit else none :=
  Silmaril.Proofs.Formats.Cbor.Drisl.Sax.translate_toEvents num cid tags v

/-- Conformance to the existing byte parser on shortest definite encodings. -/
theorem translate_encode (tags : RejectsTags num) (v : Value) (bounded : v.Encodable) :
    translate num cid v.toEvents = (parseCbor? num cid v.encode).map Events.emit := by
  rw [translate_toEvents num cid tags]
  by_cases h : canonicalMaps v = true <;> simp [parseCbor?, decode_encode v bounded, h]

end Silmaril.Formats.Cbor.Drisl.Sax
