module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.TupleStruct.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.TupleStruct

namespace Silmaril.Languages.Rust.Grammar

/-- Exact successful prefix, including ordered fields and the untouched suffix.
Identifier, decoration and type syntax are explicit delegates. -/
public theorem parseTupleStructPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {item : StructItem} :
    parseTupleStructPrefix eofByte trees = .ok (item, rest) ↔
      TupleStructPrefix (fun eof input value suffix => parseIdentPrefix eof input = .ok (value, suffix))
        (fun eof input value suffix => parseTupleFieldDecorationPrefix eof input = .ok (value, suffix))
        (fun eof input value suffix => parseTyPrefix eof input = .ok (value, suffix))
        eofByte trees item rest :=
  Proofs.parseTupleStructPrefix_iff

/-- The general item dispatcher admits the independently derived tuple struct
following its outer decoration. -/
public theorem parseItemPrefix_of_tupleStruct {eofByte : Nat} {trees input rest : List TokenTree}
    {decoration : ItemDecoration} {item : StructItem}
    (decor : parseItemDecorationPrefix eofByte trees = .ok (decoration, input))
    (tuple : TupleStructPrefix (fun eof ts v suffix => parseIdentPrefix eof ts = .ok (v, suffix))
      (fun eof ts v suffix => parseTupleFieldDecorationPrefix eof ts = .ok (v, suffix))
      (fun eof ts v suffix => parseTyPrefix eof ts = .ok (v, suffix)) eofByte input item rest) :
    parseItemPrefix eofByte trees = .ok (⟨decoration, .structItem item⟩, rest) :=
  Proofs.parseItemPrefix_of_tupleStruct decor tuple

end Silmaril.Languages.Rust.Grammar
