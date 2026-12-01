module

public import Silmaril.Formats.Email.Mime.Transfer.Thms

/-! # Content-Transfer-Encoding of one MIME entity

Import this module after framing an entity. Classify its optional mechanism
token with `Transfer.Encoding.ofField?`, use `Encoding.disposition` for
unrecognized mechanisms and `Encoding.allowedOnComposite` for the §6.4
restriction. Apply `Transfer.Decodes` or `Transfer.decode?` to the *body* octets
(`Formats.Bytes.toList` for a packed byte string). `Transfer.decode_comp` joins
that result to an inner payload grammar. `Transfer.Generated` describes sender
spellings for canonical text and binary data. -/
