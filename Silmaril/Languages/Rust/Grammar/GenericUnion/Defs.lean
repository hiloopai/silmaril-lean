module

public import Silmaril.Languages.Rust.Syntax.Items
public import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust.Grammar

/-- An ordered union body. A field consumes one step; the empty suffix needs none. -/
public inductive UnionFields
    (field : List TokenTree → Decorated StructField → List TokenTree → Prop) :
    Nat → List TokenTree → List (Decorated StructField) → Prop where
  | empty {fuel : Nat} : UnionFields field fuel [] []
  | cons {fuel : Nat} {first : TokenTree} {input rest : List TokenTree}
      {value : Decorated StructField} {values : List (Decorated StructField)}
      (head : field (first :: input) value rest)
      (tail : UnionFields field fuel rest values) :
      UnionFields field (fuel + 1) (first :: input) (value :: values)

/-- After `union`, an identifier and the two optional header delegates precede
a single physical brace group. At least one header clause is written. -/
public inductive GenericUnionPrefix
    (ident : List TokenTree → Ident → List TokenTree → Prop)
    (params : List TokenTree → Option GenericParams → List TokenTree → Prop)
    (predicates : List TokenTree → Option WhereClause → List TokenTree → Prop)
    (field : Nat → List TokenTree → Decorated StructField → List TokenTree → Prop)
    (keyword : Span) : List TokenTree → GenericUnionItem → List TokenTree → Prop where
  | brace {input afterName afterParams children rest : List TokenTree} {name : Ident}
      {generics : Option GenericParams} {whereClause : Option WhereClause}
      {opening closing : Span} {fields : List (Decorated StructField)}
      (identifier : ident input name afterName)
      (parameters : params afterName generics afterParams)
      (bounds : predicates afterParams whereClause (.group .brace opening closing children :: rest))
      (written : (generics.isSome || whereClause.isSome) = true)
      (body : UnionFields (field closing.startByte) children.length children fields) :
      GenericUnionPrefix ident params predicates field keyword input
        ⟨⟨keyword.startByte, closing.endByte⟩, keyword, name, generics, whereClause, opening, closing, fields⟩ rest

end Silmaril.Languages.Rust.Grammar
