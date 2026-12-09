module

public import Silmaril.Formats.Sqlite.Jsonb.Defs
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Header
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec

/-! # SQLite JSONB theorems: headers, recursive codec round-trips, and validity levels

Header-layer soundness, canonical minimality, exact byte-level round-trips for
canonical and non-minimal headers, full recursive `Node` encode/decode round-trips,
canonical byte-level round-trip (`encode (decodeCanonical b) = b`), and the
strict-canonical → strict → superficial validity hierarchy with separating witnesses.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Jsonb

/-- Every tag round-trips through its 4-bit wire code. -/
theorem Tag.ofCode?_code (t : Tag) : Tag.ofCode? t.code = some t :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.tag_ofCode_code t

/-- Every defined tag has wire code `< 13`. -/
theorem Tag.code_lt (t : Tag) : t.code < 13 :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.tag_code_lt t

/-- Wire codes `13..15` (and above) are reserved and rejected. -/
theorem Tag.ofCode?_reserved {c : Nat} (h : 13 ≤ c) : Tag.ofCode? c = none :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.tag_ofCode_reserved h

/-- Every `TextKind` round-trips through `Tag`. -/
theorem TextKind.ofTag?_toTag (k : TextKind) : TextKind.ofTag? k.toTag = some k :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.textKind_ofTag_toTag k

/-- Every `TextKind` tag is a valid object key tag. -/
theorem TextKind.toTag_isTextKey (k : TextKind) : k.toTag.isTextKey = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.textKind_toTag_isTextKey k

/-- Every JSONB header is between 1 and 9 bytes long. -/
theorem SizeForm.headerLen_bounds (form : SizeForm) :
    1 ≤ form.headerLen ∧ form.headerLen ≤ 9 :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.sizeForm_headerLen_bounds form

/-- `SizeForm.canonical` represents any declared payload size `< 2^64`. -/
theorem SizeForm.canonical_fits {size : Nat} (h : size < 2 ^ 64) :
    (SizeForm.canonical size).fits size = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.sizeForm_canonical_fits h

/-- `SizeForm.canonical` represents any SQLite 3.54.1 payload size `< 2^32`. -/
theorem SizeForm.canonical_fitsSqlite3541 {size : Nat} (h : size < 2 ^ 32) :
    (SizeForm.canonical size).fitsSqlite3541 size = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.sizeForm_canonical_fitsSqlite3541 h

/-- `SizeForm.canonical` achieves the minimum header length among all valid forms. -/
theorem SizeForm.canonical_minimal {form : SizeForm} {size : Nat}
    (h : form.fits size = true) :
    (SizeForm.canonical size).headerLen ≤ form.headerLen :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.sizeForm_canonical_minimal h

/-- `SizeForm.canonical` is the unique valid form of minimal header length. -/
theorem SizeForm.canonical_unique_len {form : SizeForm} {size : Nat}
    (h : form.fits size = true)
    (hlen : form.headerLen = (SizeForm.canonical size).headerLen) :
    form = SizeForm.canonical size :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.sizeForm_canonical_unique_len h hlen

/-- Big-endian encoding and decoding round-trip for values `< 256^w`. -/
theorem decodeBE_encodeBE (w n : Nat) (h : n < 256 ^ w) :
    decodeBE (encodeBE w n) = n :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.decodeBE_encodeBE w n h

/-- Encoded header byte length equals `Header.headerLen`. -/
theorem Header.encodeList_length (h : Header) :
    h.encodeList.length = h.headerLen :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.header_encodeList_length h

/-- Header encode/decode round-trip for **all** SQLite 3.54.1 headers,
both canonical and non-minimal. -/
theorem Header.decodePrefix_encodeList {h : Header} (hfit : h.fitsSqlite3541 = true)
    (off : Nat) (rest : List UInt8) :
    Header.decodePrefix off (h.encodeList ++ rest) = .ok (h, rest) :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.header_decodePrefix_encodeList hfit off rest

/-- Canonical header encode/decode round-trip for any payload size `< 2^32`. -/
theorem Header.decodePrefix_canonical (tag : Tag) {size : Nat} (h : size < 2 ^ 32)
    (off : Nat) (rest : List UInt8) :
    Header.decodePrefix off ((Header.canonical tag size).encodeList ++ rest) =
      .ok (Header.canonical tag size, rest) :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.header_decodePrefix_canonical tag h off rest

/-- Exact byte-level round-trip: any byte prefix accepted by `Header.decodePrefix`
re-encodes to the exact same bytes (preserving non-minimal size forms). -/
theorem Header.encodeList_decodePrefix {off : Nat} {bs rest : List UInt8} {h : Header}
    (hd : Header.decodePrefix off bs = .ok (h, rest)) :
    bs = h.encodeList ++ rest :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.header_encodeList_decodePrefix hd

/-- Reserved lower-nibble tag codes `13..15` are rejected with `DecodeError.reservedTag`. -/
theorem Header.decodePrefix_reservedTag (off : Nat) (b : UInt8) (rest : List UInt8)
    (h : 13 ≤ b.toNat % 16) :
    Header.decodePrefix off (b :: rest) = .error (.reservedTag (b.toNat % 16) off) :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.header_decodePrefix_reservedTag off b rest h

/-- Every decoded header satisfies `fitsSqlite3541`. -/
theorem Header.decodePrefix_fitsSqlite3541 {off : Nat} {bs rest : List UInt8} {h : Header}
    (hd : Header.decodePrefix off bs = .ok (h, rest)) :
    h.fitsSqlite3541 = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Header.header_decodePrefix_fitsSqlite3541 hd

/-! ## Recursive `Node` codec round-trips and domain characterization -/

/-- Every encoded JSONB node is at least 1 byte long. -/
theorem Node.encodeList_length_pos (n : Node) : 1 ≤ n.encodeList.length :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.encodeList_length_pos n

/-- Encode → decode round-trip at any canonicality setting and depth limit,
for all `Node`s satisfying `Node.WellFormed depthLimit`. -/
theorem decodeWith_encode (reqCanon : Bool) (depthLimit : Nat) {n : Node}
    (hwf : n.WellFormed depthLimit) :
    decodeWith reqCanon depthLimit (encode n) = .ok n :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.decodeWith_encode reqCanon depthLimit hwf

/-- Strict encode → decode round-trip on well-formed JSONB nodes. -/
theorem decode_encode {n : Node} (hwf : n.WellFormed maxDepth) :
    decode (encode n) = .ok n :=
  decodeWith_encode false maxDepth hwf

/-- Canonical encode → decode round-trip on well-formed JSONB nodes. -/
theorem decodeCanonical_encode {n : Node} (hwf : n.WellFormed maxDepth) :
    decodeCanonical (encode n) = .ok n :=
  decodeWith_encode true maxDepth hwf

/-- Option-returning encode → decode round-trip on well-formed JSONB nodes. -/
theorem decode?_encode {n : Node} (hwf : n.WellFormed maxDepth) :
    decode? (encode n) = some n := by
  simp [decode?, decode_encode hwf, Except.toOption]

/-- Every node produced by `decodeWith` is well-formed under `depthLimit`. -/
theorem decodeWith_wellFormed {reqCanon : Bool} {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith reqCanon depthLimit bytes = .ok n) :
    n.WellFormed depthLimit :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.decodeWith_wellFormed hd

/-- Canonical re-encoding is never larger than any accepted (possibly non-minimal) input. -/
theorem encode_length_le_of_decodeWith {reqCanon : Bool} {depthLimit : Nat} {bytes : Bytes}
    {n : Node} (hd : decodeWith reqCanon depthLimit bytes = .ok n) :
    (encode n).length ≤ bytes.length :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.encode_length_le_of_decodeWith hd

/-- Exact canonical byte-level round-trip: every byte string accepted by
`decodeCanonical` (or `decodeWith true`) re-encodes to the exact same bytes. -/
theorem encode_decodeCanonical {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith true depthLimit bytes = .ok n) :
    encode n = bytes :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.encode_decodeCanonical hd

/-- Re-encoding any decoded (possibly non-minimal) JSONB blob yields a canonical
blob that decodes back to the exact same `Node`. -/
theorem decode_encode_idempotent {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith false depthLimit bytes = .ok n) :
    decodeWith false depthLimit (encode n) = .ok n ∧
    decodeWith true depthLimit (encode n) = .ok n :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.decode_encode_idempotent hd

/-- `encode` is injective on well-formed `Node`s. -/
theorem encode_injective_on_wellFormed {depthLimit : Nat} {n₁ n₂ : Node}
    (h₁ : n₁.WellFormed depthLimit) (h₂ : n₂.WellFormed depthLimit)
    (heq : encode n₁ = encode n₂) : n₁ = n₂ :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.encode_injective_on_wellFormed h₁ h₂ heq

/-! ## Validity level hierarchy and separating witnesses -/

/-- Canonical strict decoding implies strict decoding with the same `Node`. -/
theorem decodeWith_canonical_implies_strict {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith true depthLimit bytes = .ok n) :
    decodeWith false depthLimit bytes = .ok n :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.decodeWith_canonical_implies_strict hd

/-- Strict validity (`json_valid(X, 8)`) implies superficial validity (`json_valid(X, 4)`). -/
theorem checkStrict_implies_checkSuperficial {bytes : Bytes}
    (h : checkStrict maxDepth bytes = true) :
    checkSuperficial bytes = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.checkStrict_implies_checkSuperficial h

/-- Superficial validity (`json_valid(X, 4)`) does NOT imply strict validity (`json_valid(X, 8)`),
witnessed by the non-minimal `NULL` header `0xC0 0x00`. -/
theorem checkSuperficial_not_implies_checkStrict :
    ∃ b : Bytes, checkSuperficial b = true ∧ checkStrict maxDepth b = false :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.checkSuperficial_not_implies_checkStrict

/-- Strict validity (`json_valid(X, 8)`) does NOT imply canonical strict validity,
witnessed by the non-minimal `INT` `"5"` header `0xC3 0x01 0x35`. -/
theorem checkStrict_not_implies_strictCanonical :
    ∃ b : Bytes, checkStrict maxDepth b = true ∧
      checkValidity (.strictCanonical maxDepth) b = false :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec.checkStrict_not_implies_strictCanonical

/-- Every well-formed `Node` encodes to a strictly valid JSONB blob. -/
theorem checkStrict_encode {depthLimit : Nat} {n : Node} (hwf : n.WellFormed depthLimit) :
    checkStrict depthLimit (encode n) = true := by
  simp [checkStrict, decodeWith_encode false depthLimit hwf, Except.isOk, Except.toBool]

/-- Every well-formed `Node` (under `maxDepth`) encodes to a superficially valid JSONB blob. -/
theorem checkSuperficial_encode {n : Node} (hwf : n.WellFormed maxDepth) :
    checkSuperficial (encode n) = true :=
  checkStrict_implies_checkSuperficial (checkStrict_encode hwf)

end Silmaril.Formats.Sqlite.Jsonb
