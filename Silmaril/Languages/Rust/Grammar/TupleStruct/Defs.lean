module

public import Silmaril.Languages.Rust.Syntax.Items
public import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust.Grammar

/-- A field ends at child EOF or owns one following comma (including a trailing one). -/
public inductive TupleFieldEnd : List TokenTree → Option Span → List TokenTree → Prop where
  | eof : TupleFieldEnd [] none []
  | comma {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      TupleFieldEnd (.leaf span (.punct ',' spacing) :: rest) (some span) rest

/-- The shared tuple field retains decoration and type, the type's span, and its
own comma. Decoration and type are the only delegated syntax. -/
public inductive TupleFieldPrefix
    (decor : List TokenTree → ItemDecoration → List TokenTree → Prop)
    (ty : List TokenTree → Ty → List TokenTree → Prop) :
    List TokenTree → Decorated TupleField → List TokenTree → Prop where
  | field {input afterDecor afterType rest : List TokenTree} {decoration : ItemDecoration}
      {value : Ty} {comma : Option Span}
      (decorationPrefix : decor input decoration afterDecor)
      (typePrefix : ty afterDecor value afterType)
      (ending : TupleFieldEnd afterType comma rest) :
      TupleFieldPrefix decor ty input ⟨decoration, ⟨value.span, value, comma⟩⟩ rest

/-- A complete group of ordered tuple fields. Each field spends one step,
including the final field; an empty child suffix needs no fuel. -/
public inductive TupleFields
    (field : List TokenTree → Decorated TupleField → List TokenTree → Prop) :
    Nat → List TokenTree → List (Decorated TupleField) → Prop where
  | empty {fuel : Nat} : TupleFields field fuel [] []
  | cons {fuel : Nat} {first : TokenTree} {input rest : List TokenTree}
      {value : Decorated TupleField} {values : List (Decorated TupleField)}
      (head : field (first :: input) value rest)
      (tail : TupleFields field fuel rest values) :
      TupleFields field (fuel + 1) (first :: input) (value :: values)

/-- One unraw `struct`, identifier, physical parenthesis group, and semicolon.
The child delegates receive the closing parenthesis's start byte. -/
public inductive TupleStructPrefix
    (ident : Nat → List TokenTree → Ident → List TokenTree → Prop)
    (decor : Nat → List TokenTree → ItemDecoration → List TokenTree → Prop)
    (ty : Nat → List TokenTree → Ty → List TokenTree → Prop) (eofByte : Nat) :
    List TokenTree → StructItem → List TokenTree → Prop where
  | tuple {keyword openParen closeParen semi : Span} {spacing : Spacing}
      {name : Ident} {input children rest : List TokenTree} {fields : List (Decorated TupleField)}
      (identifier : ident eofByte input name
        (.group .paren openParen closeParen children :: .leaf semi (.punct ';' spacing) :: rest))
      (body : TupleFields (TupleFieldPrefix (decor closeParen.startByte) (ty closeParen.startByte))
        children.length children fields) :
      TupleStructPrefix ident decor ty eofByte (.leaf keyword (.word "struct") :: input)
        ⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, .tuple openParen closeParen fields semi⟩ rest

end Silmaril.Languages.Rust.Grammar
