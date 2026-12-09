module

public import Silmaril.Languages.Rust.Grammar.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Grammar.Items
import Silmaril.Proofs.Languages.Rust.Grammar.AssociatedItem

namespace Silmaril.Languages.Rust.Grammar

/-- Exact members and sibling suffix, with the independent context rules. -/
public theorem parseAssociatedMemberPrefix_iff {mode : AssociatedItemMode} {eofByte : Nat}
    {attrs : List Attribute} {trees rest : List TokenTree} {item : Decorated AssociatedItem} :
    parseAssociatedMemberPrefix mode eofByte attrs trees = .ok (item, rest) ↔
      CheckedAssociatedMember mode eofByte attrs trees item rest :=
  Proofs.parseAssociatedMemberPrefix_iff

/-- Exact grouped body, including attribute placement, order, and suffix.
Attribute syntax and the existing identifier/type/function parsers are explicit delegates. -/
public theorem parseOrderedAssociatedBodyPrefix_iff {mode : AssociatedItemMode} {eofByte : Nat}
    {trees rest : List TokenTree} {body : OrderedAssociatedBody} :
    parseOrderedAssociatedBodyPrefix mode eofByte trees = .ok (body, rest) ↔
      CheckedOrderedAssociatedBody mode trees body rest :=
  Proofs.parseOrderedAssociatedBodyPrefix_iff

end Silmaril.Languages.Rust.Grammar
