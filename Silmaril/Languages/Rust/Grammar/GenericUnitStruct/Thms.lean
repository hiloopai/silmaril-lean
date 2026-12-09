module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.GenericUnitStruct.Defs
public import Silmaril.Languages.Rust.Grammar.Items
import Silmaril.Proofs.Languages.Rust.Grammar.GenericUnitStruct

namespace Silmaril.Languages.Rust.Grammar

/-- After item decoration and the unraw `struct` keyword, the item parser
returns this exact generic unit carrier and suffix iff the independent rule
holds with the existing identifier and header delegates. -/
public theorem parseItemPrefix_genericUnitStruct_iff {eofByte : Nat} {keyword : Span}
    {trees input rest : List TokenTree} {decoration : ItemDecoration} {item : GenericUnitStructItem}
    (decor : parseItemDecorationPrefix eofByte trees = .ok (decoration, .leaf keyword (.word "struct") :: input)) :
    parseItemPrefix eofByte trees = .ok (⟨decoration, .genericUnitStructItem item⟩, rest) ↔
      GenericUnitStructPrefix
        (fun ts value suffix => parseIdentPrefix eofByte ts = .ok (value, suffix))
        (fun ts value suffix => parseGenericParamsPrefix eofByte ts = .ok (value, suffix))
        (fun ts value suffix => parseWhereClausePrefix eofByte ts = .ok (value, suffix))
        keyword input item rest :=
  Proofs.parseItemPrefix_genericUnitStruct_iff decor

end Silmaril.Languages.Rust.Grammar
