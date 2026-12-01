module

public import Silmaril.Formats.Email.Mime.Entity.Thms

/-! # Internet MIME entity syntax and semantics

Use `Entity.MessageEntity` for a MIME 1.0 message, `Entity.PartEntity` for
a complete body part and `Entity.Body` for normalized headers and body octets. Supply `Entity.IMF` (or `IMF.ofParsers`) for shared header fields,
msg-id and semantic messages. The syntax modules pin RFC 2045 and RFC 2046.
Present malformed fields fail strict syntax. The optional RFC 2045 §5.2
invalid-field fallback is outside this profile.
`splitMultipart?_iff` characterizes all successful splits.
`leaf_comp_iff`, `flat_multipart_iff` and `encapsulated_iff` expose the exact
subrelations, including the octets and IMF evidence required at each stage. -/
