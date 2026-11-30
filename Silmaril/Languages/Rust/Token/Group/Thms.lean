module

public import Silmaril.Languages.Rust.Token.Group
public import Silmaril.Languages.Rust.Token.Group.Defs
import Silmaril.Proofs.Languages.Rust.Token.Group

namespace Silmaril.Languages.Rust

/-- Grouping succeeds exactly when the raw kinds have properly nested physical
delimiters. The scan starts and ends with an empty stack. Synthetic doc-comment
brackets and the leaves from a split lifetime are outside the delimiter scan. -/
public theorem group_succeeds_iff_balanced (raw : RawStream) :
    (∃ stream, group raw = .ok stream) ↔
      scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) [] = some [] :=
  Proofs.group_succeeds_iff_balanced raw

/-- Successful grouping preserves the raw stream's profile and EOF byte offset. -/
public theorem group_preserves_profile_eofByte {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) : stream.profile = raw.profile ∧ stream.eofByte = raw.eofByte :=
  Proofs.group_preserves_profile_eofByte h

end Silmaril.Languages.Rust
