module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.GenericUnitStruct.Defs
public import Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Generics

namespace Silmaril.Languages.Rust.Grammar

private theorem parseStruct_genericUnit_iff {eofByte : Nat} {keyword : Span}
    {input rest : List TokenTree} {item : GenericUnitStructItem} :
    parseStruct eofByte keyword input = .ok (.genericUnitStructItem item, rest) ↔
      GenericUnitStructPrefix
        (fun ts value suffix => parseIdentPrefix eofByte ts = .ok (value, suffix))
        (fun ts value suffix => parseGenericParamsPrefix eofByte ts = .ok (value, suffix))
        (fun ts value suffix => parseWhereClausePrefix eofByte ts = .ok (value, suffix))
        keyword input item rest := by
  constructor
  · intro h
    simp only [parseStruct, bind, Except.bind, pure, Except.pure] at h
    cases hi : parseIdentPrefix eofByte input with
    | error => simp [hi] at h
    | ok named =>
      obtain ⟨name, afterName⟩ := named
      simp only [hi] at h
      split at h
      · split at h <;> simp at h
      · cases hp : parseGenericParamsPrefix eofByte afterName with
        | error => simp [hp] at h
        | ok p =>
          obtain ⟨params, afterParams⟩ := p
          simp only [hp] at h
          cases hw : parseWhereClausePrefix eofByte afterParams with
          | error => simp [hw] at h
          | ok w =>
            obtain ⟨clause, afterWhere⟩ := w
            simp only [hw] at h
            split at h
            · split at h
              · contradiction
              · split at h <;> simp at h
            · split at h
              · rename_i written
                cases h
                exact .unit hi hp hw written
              · simp at h
            · contradiction
  · intro h
    cases h with
    | unit hi hp hw written =>
      simp only [parseStruct, bind, Except.bind, hi]
      split
      · rename_i opening closing children tail
        have emptyParams : parseGenericParamsPrefix eofByte
            (.group .paren opening closing children :: tail) = .ok (none, .group .paren opening closing children :: tail) := rfl
        rw [emptyParams] at hp
        cases hp
        have emptyWhere : parseWhereClausePrefix eofByte
            (.group .paren opening closing children :: tail) = .ok (none, .group .paren opening closing children :: tail) := rfl
        rw [emptyWhere] at hw
        simp at hw
      · simp only [hp, hw, written, ite_true, pure, Except.pure]

public theorem Proofs.parseItemPrefix_genericUnitStruct_iff {eofByte : Nat} {keyword : Span}
    {trees input rest : List TokenTree} {decoration : ItemDecoration} {item : GenericUnitStructItem}
    (decor : parseItemDecorationPrefix eofByte trees = .ok (decoration, .leaf keyword (.word "struct") :: input)) :
    parseItemPrefix eofByte trees = .ok (⟨decoration, .genericUnitStructItem item⟩, rest) ↔
      GenericUnitStructPrefix
        (fun ts value suffix => parseIdentPrefix eofByte ts = .ok (value, suffix))
        (fun ts value suffix => parseGenericParamsPrefix eofByte ts = .ok (value, suffix))
        (fun ts value suffix => parseWhereClausePrefix eofByte ts = .ok (value, suffix))
        keyword input item rest := by
  cases ha : ItemSequence.parseOuterAttrs eofByte trees with
  | error => simp [parseItemDecorationPrefix, ha, bind, Except.bind] at decor
  | ok result =>
    obtain ⟨attrs, afterAttrs⟩ := result
    have hd : decorate attrs afterAttrs = .ok (decoration, .leaf keyword (.word "struct") :: input) := by
      simpa [parseItemDecorationPrefix, ha, bind, Except.bind] using decor
    rw [← parseStruct_genericUnit_iff]
    simp only [parseItemPrefix, ha, itemBudget, parseDecoratedItem, hd, parseItemBody, bind, Except.bind]
    cases parseStruct eofByte keyword input with
    | error => simp
    | ok result => cases result; simp [pure, Except.pure]

end Silmaril.Languages.Rust.Grammar
