module

public import Silmaril.Formats.Sqlite.Jsonb.Defs
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Header

/-! # SQLite JSONB theorems: tags, payload-size forms, and header codec

Header-layer soundness, canonical minimality, and exact byte-level round-trip
theorems for both canonical and non-minimal SQLite 3.54.1 JSONB headers.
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

end Silmaril.Formats.Sqlite.Jsonb
