module

public import Silmaril.Formats.Email.Mime.EncodedWord.Thms

/-! # RFC 2047 encoded-words in IMF header fields

Import this module after tokenizing a header. Supply the token's exact octets
and its syntactic `Site` to `EncodedWord.receive`. Successful interpretations
embed into the `Decodes` relation and compose via `receive_comp`. See the
[integration contract](EncodedWord/README.md) for generation and display. -/
