module

public import Silmaril.Formats.Email.Mime.Entity.Thms
public import Silmaril.Formats.Email.Mime.Entity.CanonicalText.Thms

/-! # Internet MIME entity syntax and semantics

Use `Entity.MessageEntity` for a MIME 1.0 message, `Entity.PartEntity` for
a complete body part and `Entity.Body` for normalized headers and body octets. Supply `Entity.IMF` (or `IMF.ofParsers`) for shared header fields,
msg-id and semantic messages. The syntax modules pin RFC 2045 and RFC 2046.
Present malformed fields fail strict syntax. The optional RFC 2045 §5.2
invalid-field fallback is outside this profile.
`splitMultipart?_iff` characterizes all successful splits.
`leaf_comp_iff`, `flat_multipart_iff` and `encapsulated_iff` expose the exact
subrelations, including the octets and IMF evidence required at each stage.

An ordinary leaf stores arbitrary transfer-decoded bytes. For a canonical
text witness, call `CanonicalText.check {} (effectiveType ctx h) payload`
on that leaf, or `CanonicalText.decodeLeaf? {} r ctx h wire` on an encoded
body. Apply `check_iff` or `decodeLeaf?_iff` to a successful check to obtain
the line-break and charset properties for those same bytes. The default
implements US-ASCII text/plain. Supply a `CanonicalText.Profile` for other
charsets, subtype charset rules or agreed controls. -/
