module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.GenericUnion.Defs
public import Silmaril.Languages.Rust.Grammar.Items
import Silmaril.Proofs.Languages.Rust.Grammar.GenericUnion

namespace Silmaril.Languages.Rust.Grammar

/-- Exact successful prefix following decoration and the unraw `union`
spelling. The identifier, header and named-field syntax are explicit delegates. -/
public theorem parseItemPrefix_genericUnion_iff {eofByte : Nat} {keyword : Span}
    {trees input rest : List TokenTree} {decoration : ItemDecoration} {item : GenericUnionItem}
    (decor : parseItemDecorationPrefix eofByte trees = .ok (decoration, .leaf keyword (.word "union") :: input)) :
    parseItemPrefix eofByte trees = .ok (⟨decoration, .genericUnionItem item⟩, rest) ↔
      GenericUnionPrefix
        (fun ts v suffix => parseIdentPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseGenericParamsPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseWhereClausePrefix eofByte ts = .ok (v, suffix))
        (fun eof ts v suffix => parseUnionFieldPrefix eof ts = .ok (v, suffix)) keyword input item rest :=
  Proofs.parseItemPrefix_genericUnion_iff decor

end Silmaril.Languages.Rust.Grammar
