module

public import Silmaril.Languages.Rust.Grammar.GeneralizedItem.Defs
public import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Proofs.Languages.Rust.Grammar.GeneralizedItem

namespace Silmaril.Languages.Rust.Grammar

/-- Exact selected prefix correspondence, including arbitrary sibling suffix. -/
public theorem parseGeneralizedItemPrefixWithFuel_iff {fuel eof : Nat} {trees suffix : List TokenTree}
    {item : Decorated GeneralizedItem} :
    parseGeneralizedItemPrefixWithFuel fuel eof trees = .ok (item, suffix) ↔
      ∃ attrs input, ItemSequence.parseOuterAttrs eof trees = .ok (attrs, input) ∧
        GeneralizedEntry fuel eof attrs input item suffix :=
  Proofs.parseGeneralizedItemPrefixWithFuel_iff

/-- The file parser consumes a complete forward-ordered sequence, recursively
using the same production choices for each inline module. -/
public theorem parseGeneralizedItemFileTrees_iff {eof : Nat} {trees : List TokenTree}
    {file : GeneralizedItemFile} :
    parseGeneralizedItemFileTrees eof trees = .ok file ↔ GeneralizedFileSyntax eof trees file :=
  Proofs.parseGeneralizedItemFileTrees_iff

/-- Every default item prefix lifts with identical decoration, exact legacy
value on projection, and the same unconsumed siblings. -/
public theorem generalizedItem_of_legacy {eof : Nat} {trees rest : List TokenTree} {item : Decorated Item}
    (h : parseItemPrefix eof trees = .ok (item, rest)) :
    ∃ selected, parseGeneralizedItemPrefix eof trees = .ok (selected, rest) ∧
      selected.decoration = item.decoration ∧ projectLegacyItem selected.value = some item.value :=
  Proofs.generalizedItem_of_legacy h

/-- Every default file succeeds in the selected entry. Projecting the result
recovers the *whole* original file, including exact nested order and fields. -/
public theorem generalizedFile_of_legacy {eof : Nat} {trees : List TokenTree} {file : ItemFile}
    (h : parseItemFileTrees eof trees = .ok file) :
    ∃ selected, parseGeneralizedItemFileTrees eof trees = .ok selected ∧ projectLegacyItemFile selected = some file :=
  Proofs.generalizedFile_of_legacy h

end Silmaril.Languages.Rust.Grammar
