module

public import Silmaril.Languages.Rust.Grammar.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Proofs.Languages.Rust.Grammar.AssociatedItem

namespace Silmaril.Languages.Rust.Grammar

/-- Exact members and sibling suffix, with the independent context rules. -/
public theorem parseAssociatedMemberPrefix_iff {mode : AssociatedItemMode} {eofByte : Nat}
    {attrs : List Attribute} {trees rest : List TokenTree} {item : Decorated AssociatedItem} :
    parseAssociatedMemberPrefix mode eofByte attrs trees = .ok (item, rest) ↔
      CheckedAssociatedMember mode eofByte attrs trees item rest :=
  Proofs.parseAssociatedMemberPrefix_iff

/-- Sequence any independently specified member parser with the existing attribute rules. -/
public theorem parseAssociated_entries_iff {α : Type} {eofByte : Nat} {trees : List TokenTree}
    {parse : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)}
    {entry : List Attribute → List TokenTree → α → List TokenTree → Prop}
    (entry_iff : ∀ {as ts a rest}, parse as ts = .ok (a, rest) ↔ entry as ts a rest)
    {attrs : List Attribute} {members : List α} :
    ItemSequence.parseAssociated eofByte trees parse = .ok (attrs, members) ↔
      AssociatedEntriesOf (fun ts result => parseAttributePrefix eofByte ts = .ok result)
        entry (trees.length + 1) true [] trees attrs members :=
  Proofs.parseAssociated_entries_iff entry_iff

/-- Exact grouped body, including attribute placement, order, and suffix.
Attribute syntax and the existing identifier/type/function parsers are explicit delegates. -/
public theorem parseOrderedAssociatedBodyPrefix_iff {mode : AssociatedItemMode} {eofByte : Nat}
    {trees rest : List TokenTree} {body : OrderedAssociatedBody} :
    parseOrderedAssociatedBodyPrefix mode eofByte trees = .ok (body, rest) ↔
      CheckedOrderedAssociatedBody mode trees body rest :=
  Proofs.parseOrderedAssociatedBodyPrefix_iff

end Silmaril.Languages.Rust.Grammar
