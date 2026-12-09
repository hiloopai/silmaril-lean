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

/-- Successful grouping preserves physical literals as an ordered subsequence of
all grouped literal leaves, with their kinds, spellings, and byte spans intact.
The grouped projection may also include strings generated from doc comments. -/
public theorem group_literalLeaves_sublist {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) :
    (raw.lexemes.filterMap Lexeme.literalLeaf?).Sublist (TokenTree.literalLeavesIn stream.trees) :=
  (Proofs.group_literalLeaves h).1

/-- In the absence of raw doc comments, the grouped literal leaves are exactly
the physical raw literals in order, including those inside nested groups. -/
public theorem group_literalLeaves_eq_of_no_doc_comments {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) (noDocs : .docComment ∉ raw.lexemes.map Lexeme.kind) :
    TokenTree.literalLeavesIn stream.trees = raw.lexemes.filterMap Lexeme.literalLeaf? :=
  (Proofs.group_literalLeaves h).2 noDocs

/-- Exact agreement with the independent forward-order grouping relation.
This covers all tree payloads, endpoints, raw-adjacency spacing, split
lifetimes, dropped trivia, doc attributes and first delimiter diagnostics.
On success use `group_preserves_profile_eofByte` for the remaining fields. -/
public theorem group_result_iff (raw : RawStream) (result : Except Diagnostic (List TokenTree)) :
    (group raw).map TokenStream.trees = result ↔ Grouping.Run raw.eofByte raw.lexemes [] [] result :=
  Proofs.group_result_iff raw result

end Silmaril.Languages.Rust
