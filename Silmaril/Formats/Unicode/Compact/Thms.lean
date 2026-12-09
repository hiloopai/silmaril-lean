module

public import Silmaril.Formats.Unicode.Compact.Defs
import Silmaril.Proofs.Formats.Unicode.Compact

/-!
# Compact strings: lemmas

* **Canonical representation.** `decode?_encode`: `encode` is a representation of the text;
  `encode_canonical`; `eq_encode`/`canonical_iff`: a canonical representation is determined by
  its text. Non-canonical UTF-16 payloads of Latin-1 text decode too (see the tests), so the
  canonicality hypothesis is needed.
* **Tag and length**, for counts below the tag bit (`Fits`): `isTagged_taggedLength_latin1`,
  `isTagged_taggedLength_utf16`, `untag_taggedLength_utf16`, `payloadLength_taggedLength`;
  `ofPayload?_payload`: a payload is read back from its tagged length; `payload_of_ofPayload?`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.CompactString

theorem isTagged_or (k n : Nat) : isTagged k (n ||| tag k) = true :=
  Silmaril.Proofs.Formats.Unicode.Compact.isTagged_or k n

theorem untag_or {k n : Nat} (h : n < tag k) : untag k (n ||| tag k) = n :=
  Silmaril.Proofs.Formats.Unicode.Compact.untag_or h

theorem isTagged_of_lt {k n : Nat} (h : n < tag k) : isTagged k n = false :=
  Silmaril.Proofs.Formats.Unicode.Compact.isTagged_of_lt h

theorem isTagged_taggedLength_latin1 {k : Nat} {bs : List UInt8} (h : bs.length < tag k) :
    isTagged k (taggedLength k (.latin1 bs)) = false :=
  Silmaril.Proofs.Formats.Unicode.Compact.isTagged_taggedLength_latin1 h

theorem isTagged_taggedLength_utf16 (k : Nat) (us : List UInt16) :
    isTagged k (taggedLength k (.utf16 us)) = true :=
  Silmaril.Proofs.Formats.Unicode.Compact.isTagged_taggedLength_utf16 k us

theorem untag_taggedLength_utf16 {k : Nat} {us : List UInt16} (h : us.length < tag k) :
    untag k (taggedLength k (.utf16 us)) = us.length :=
  Silmaril.Proofs.Formats.Unicode.Compact.untag_taggedLength_utf16 h

theorem length_serialize_little (us : List UInt16) :
    (Silmaril.Formats.Utf16.serialize .little us).length = 2 * us.length :=
  Silmaril.Proofs.Formats.Unicode.Compact.length_serialize_little us

theorem payloadLength_taggedLength {k : Nat} {x : CompactString} (h : Fits k x) :
    payloadLength k (taggedLength k x) = (payload x).length :=
  Silmaril.Proofs.Formats.Unicode.Compact.payloadLength_taggedLength h

theorem ofPayload?_payload {k : Nat} {x : CompactString} (h : Fits k x) :
    ofPayload? k (taggedLength k x) (payload x) = some x :=
  Silmaril.Proofs.Formats.Unicode.Compact.ofPayload?_payload h

theorem payload_of_ofPayload? {k n : Nat} {bytes : List UInt8} {x : CompactString}
    (h : ofPayload? k n bytes = some x) : payload x = bytes :=
  Silmaril.Proofs.Formats.Unicode.Compact.payload_of_ofPayload? h

theorem decode?_encode (cs : List Char) : decode? (encode cs) = some cs :=
  Silmaril.Proofs.Formats.Unicode.Compact.decode?_encode cs

theorem encode_canonical (cs : List Char) : Canonical (encode cs) :=
  Silmaril.Proofs.Formats.Unicode.Compact.encode_canonical cs

/-- A canonical representation is determined by its text. -/
theorem eq_encode {x : CompactString} {cs : List Char} (hd : decode? x = some cs)
    (hc : Canonical x) : x = encode cs :=
  Silmaril.Proofs.Formats.Unicode.Compact.eq_encode hd hc

theorem canonical_iff {x : CompactString} {cs : List Char} (hd : decode? x = some cs) :
    Canonical x ↔ x = encode cs :=
  Silmaril.Proofs.Formats.Unicode.Compact.canonical_iff hd

end Silmaril.Formats.Unicode.CompactString

end
