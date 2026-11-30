module

public import Silmaril.Languages.Rust.Token.Lex
import Silmaril.Proofs.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

/-- Successful scanning preserves the entire input spelling and byte length,
including leading, interior, and trailing trivia. -/
public theorem lex_lossless {source : String} {raw : RawStream} (h : lex source = .ok raw) :
    String.join (raw.lexemes.map Lexeme.text) = source ∧ raw.eofByte = source.utf8ByteSize :=
  Proofs.lex_lossless h

end Silmaril.Languages.Rust
