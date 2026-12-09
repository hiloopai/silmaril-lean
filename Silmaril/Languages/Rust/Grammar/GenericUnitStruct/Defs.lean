module

public import Silmaril.Languages.Rust.Syntax.Items
public import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust.Grammar

/-- After the `struct` keyword, consume an identifier, optional generic parameters,
an optional `where` clause, and a semicolon. At least one header clause must
be written. The identifier and two header delegates run in source order. -/
public inductive GenericUnitStructPrefix
    (ident : List TokenTree → Ident → List TokenTree → Prop)
    (params : List TokenTree → Option GenericParams → List TokenTree → Prop)
    (predicates : List TokenTree → Option WhereClause → List TokenTree → Prop)
    (keyword : Span) : List TokenTree → GenericUnitStructItem → List TokenTree → Prop where
  | unit {input afterName afterParams rest : List TokenTree} {name : Ident}
      {generics : Option GenericParams} {whereClause : Option WhereClause}
      {semi : Span} {spacing : Spacing}
      (identifier : ident input name afterName)
      (parameters : params afterName generics afterParams)
      (bounds : predicates afterParams whereClause (.leaf semi (.punct ';' spacing) :: rest))
      (written : (generics.isSome || whereClause.isSome) = true) :
      GenericUnitStructPrefix ident params predicates keyword input
        ⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, generics, whereClause, semi⟩ rest

end Silmaril.Languages.Rust.Grammar
