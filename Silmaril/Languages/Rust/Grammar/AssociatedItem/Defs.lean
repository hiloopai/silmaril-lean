module

public import Silmaril.Languages.Rust.Syntax.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Grammar.Attribute
public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.MacroInvocation.Defs
public import Silmaril.Languages.Rust.Grammar.SimplePath
public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
public import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust.Grammar

/-- Mode-specific type-member body. The sibling suffix begins after `;`. -/
public inductive AssociatedTypePrefix
    (ident : List TokenTree → Ident → List TokenTree → Prop)
    (ty : List TokenTree → Ty → List TokenTree → Prop) (keyword : Span) :
    AssociatedItemMode → List TokenTree → AssociatedTypeItem → List TokenTree → Prop where
  | required {input rest : List TokenTree} {name : Ident} {semi : Span} {spacing : Spacing}
      (identifier : ident input name (.leaf semi (.punct ';' spacing) :: rest)) :
      AssociatedTypePrefix ident ty keyword .traitDecl input
        ⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, .required semi⟩ rest
  | definition {input rhs rest : List TokenTree} {name : Ident} {value : Ty}
      {eq semi : Span} {eqSpacing semiSpacing : Spacing}
      (identifier : ident input name (.leaf eq (.punct '=' eqSpacing) :: rhs))
      (rhsType : ty rhs value (.leaf semi (.punct ';' semiSpacing) :: rest)) :
      AssociatedTypePrefix ident ty keyword .traitImpl input
        ⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, .definition eq value semi⟩ rest

/-- Exact siblings for the bounded const ending. The decimal and the
semicolon are separate leaves, with no intervening expression syntax. -/
public inductive AssociatedConstEnd : AssociatedItemMode → List TokenTree →
    AssociatedConstBody → Span → List TokenTree → Prop where
  | required {semi : Span} {spacing : Spacing} {rest : List TokenTree} :
      AssociatedConstEnd .traitDecl (.leaf semi (.punct ';' spacing) :: rest) (.required semi) semi rest
  | initialized {mode : AssociatedItemMode} {eq literal semi : Span} {digits : String}
      {eqSpacing semiSpacing : Spacing} {rest : List TokenTree} :
      AssociatedConstEnd mode
        (.leaf eq (.punct '=' eqSpacing) :: .leaf literal (.decimal digits) :: .leaf semi (.punct ';' semiSpacing) :: rest)
        (.initialized eq (.natLit literal digits) semi) semi rest

/-- Shared const header, followed by the mode-specific ending. -/
public inductive AssociatedConstPrefix
    (ident : List TokenTree → Ident → List TokenTree → Prop)
    (ty : List TokenTree → Ty → List TokenTree → Prop) (keyword : Span) (mode : AssociatedItemMode) :
    List TokenTree → AssociatedConstItem → List TokenTree → Prop where
  | written {input afterColon afterType rest : List TokenTree} {name : Ident} {value : Ty}
      {colon semi : Span} {spacing : Spacing} {body : AssociatedConstBody}
      (identifier : ident input name (.leaf colon (.punct ':' spacing) :: afterColon))
      (notPathSeparator : splitSimplePathSeparator (.leaf colon (.punct ':' spacing) :: afterColon) = none)
      (typeSyntax : ty afterColon value afterType)
      (ending : AssociatedConstEnd mode afterType body semi rest) :
      AssociatedConstPrefix ident ty keyword mode input
        ⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, colon, value, body⟩ rest

/-- Item-position terminator: braces leave the suffix untouched, whereas
parentheses and brackets own one following semicolon. -/
public inductive AssociatedMacroEnd : Delimiter → List TokenTree → Option Span → List TokenTree → Prop where
  | brace {rest : List TokenTree} : AssociatedMacroEnd .brace rest none rest
  | semi {delimiter : Delimiter} {span : Span} {spacing : Spacing} {rest : List TokenTree}
      (notBrace : delimiter ≠ .brace) :
      AssociatedMacroEnd delimiter (.leaf span (.punct ';' spacing) :: rest) (some span) rest

/-- An ordered member after the body sequence has gathered its outer attributes. -/
public inductive AssociatedMemberPrefix
    (visibility : List TokenTree → Option Visibility → List TokenTree → Prop)
    (ident : List TokenTree → Ident → List TokenTree → Prop)
    (ty : List TokenTree → Ty → List TokenTree → Prop)
    (fn : List TokenTree → AssociatedFn → List TokenTree → Prop)
    (mode : AssociatedItemMode) (attrs : List Attribute) :
    List TokenTree → Decorated AssociatedItem → List TokenTree → Prop where
  | typeItem {input suffix rest : List TokenTree} {keyword : Span} {value : AssociatedTypeItem}
      (decoration : visibility input none (.leaf keyword (.word "type") :: suffix))
      (member : AssociatedTypePrefix ident ty keyword mode suffix value rest) :
      AssociatedMemberPrefix visibility ident ty fn mode attrs input ⟨⟨attrs, none⟩, .typeItem value⟩ rest
  | function {input tail rest : List TokenTree} {vis : Option Visibility} {value : AssociatedFn} {keyword : Span}
      (decoration : visibility input vis (.leaf keyword (.word "fn") :: tail))
      (member : fn (.leaf keyword (.word "fn") :: tail) value rest) :
      AssociatedMemberPrefix visibility ident ty fn mode attrs input ⟨⟨attrs, vis⟩, .function value⟩ rest
  | constItem {input tail rest : List TokenTree} {vis : Option Visibility} {keyword : Span}
      {value : AssociatedConstItem}
      (decoration : visibility input vis (.leaf keyword (.word "const") :: tail))
      (allowsVisibility : mode = .inherentImpl ∨ vis = none)
      (member : AssociatedConstPrefix ident ty keyword mode tail value rest) :
      AssociatedMemberPrefix visibility ident ty fn mode attrs input ⟨⟨attrs, vis⟩, .constItem value⟩ rest
  | macroItem {input head afterGroup rest : List TokenTree} {value : MacroInvocation} {semi : Option Span}
      (decoration : visibility input none head)
      (notType : ∀ keyword tail, head ≠ .leaf keyword (.word "type") :: tail)
      (notFn : ∀ keyword tail, head ≠ .leaf keyword (.word "fn") :: tail)
      (notConst : ∀ keyword tail, head ≠ .leaf keyword (.word "const") :: tail)
      (invocation : BareMacroInvocationPrefix head value afterGroup)
      (ending : AssociatedMacroEnd value.payload.delimiter afterGroup semi rest) :
      AssociatedMemberPrefix visibility ident ty fn mode attrs input ⟨⟨attrs, none⟩, .macroItem ⟨value, semi⟩⟩ rest

/-- Attribute placement and forward-ordered members. `leading` permits inner
attributes before any member; `pending` contains that member's outer attrs. -/
public inductive AssociatedEntries
    (attr : List TokenTree → Option (Attribute × List TokenTree) → Prop)
    (entry : List Attribute → List TokenTree → Decorated AssociatedItem → List TokenTree → Prop) :
    Nat → Bool → List Attribute → List TokenTree → List Attribute → List (Decorated AssociatedItem) → Prop where
  | done {fuel : Nat} {leading : Bool} (stop : attr [] none) :
      AssociatedEntries attr entry (fuel + 1) leading [] [] [] []
  | inner {fuel : Nat} {trees next : List TokenTree} {a : Attribute} {bang : Span}
      {attrs : List Attribute} {items : List (Decorated AssociatedItem)}
      (read : attr trees (some (a, next))) (style : a.style = .inner bang)
      (tail : AssociatedEntries attr entry fuel true [] next attrs items) :
      AssociatedEntries attr entry (fuel + 1) true [] trees (a :: attrs) items
  | outer {fuel : Nat} {leading : Bool} {pending attrs : List Attribute}
      {trees next : List TokenTree} {a : Attribute} {items : List (Decorated AssociatedItem)}
      (read : attr trees (some (a, next))) (style : a.style = .outer)
      (tail : AssociatedEntries attr entry fuel leading (pending ++ [a]) next attrs items) :
      AssociatedEntries attr entry (fuel + 1) leading pending trees attrs items
  | member {fuel : Nat} {leading : Bool} {pending attrs : List Attribute} {trees next : List TokenTree}
      {value : Decorated AssociatedItem} {items : List (Decorated AssociatedItem)}
      (notDone : trees ≠ [] ∨ pending ≠ []) (noAttr : attr trees none)
      (read : entry pending trees value next)
      (tail : AssociatedEntries attr entry fuel false [] next attrs items) :
      AssociatedEntries attr entry (fuel + 1) leading pending trees attrs (value :: items)

/-- Attribute sequencing independently of the member's result carrier. -/
public inductive AssociatedEntriesOf {α : Type}
    (attr : List TokenTree → Option (Attribute × List TokenTree) → Prop)
    (entry : List Attribute → List TokenTree → α → List TokenTree → Prop) :
    Nat → Bool → List Attribute → List TokenTree → List Attribute → List α → Prop where
  | done {fuel : Nat} {leading : Bool} (stop : attr [] none) :
      AssociatedEntriesOf attr entry (fuel + 1) leading [] [] [] []
  | inner {fuel : Nat} {trees next : List TokenTree} {a : Attribute} {bang : Span}
      {attrs : List Attribute} {items : List α}
      (read : attr trees (some (a, next))) (style : a.style = .inner bang)
      (tail : AssociatedEntriesOf attr entry fuel true [] next attrs items) :
      AssociatedEntriesOf attr entry (fuel + 1) true [] trees (a :: attrs) items
  | outer {fuel : Nat} {leading : Bool} {pending attrs : List Attribute}
      {trees next : List TokenTree} {a : Attribute} {items : List α}
      (read : attr trees (some (a, next))) (style : a.style = .outer)
      (tail : AssociatedEntriesOf attr entry fuel leading (pending ++ [a]) next attrs items) :
      AssociatedEntriesOf attr entry (fuel + 1) leading pending trees attrs items
  | member {fuel : Nat} {leading : Bool} {pending attrs : List Attribute} {trees next : List TokenTree}
      {value : α} {items : List α}
      (notDone : trees ≠ [] ∨ pending ≠ []) (noAttr : attr trees none)
      (read : entry pending trees value next)
      (tail : AssociatedEntriesOf attr entry fuel false [] next attrs items) :
      AssociatedEntriesOf attr entry (fuel + 1) leading pending trees attrs (value :: items)

/-- The complete brace group and untouched enclosing siblings. -/
public inductive OrderedAssociatedBodyPrefix
    (attr : Nat → List TokenTree → Option (Attribute × List TokenTree) → Prop)
    (entry : Nat → List Attribute → List TokenTree → Decorated AssociatedItem → List TokenTree → Prop) :
    List TokenTree → OrderedAssociatedBody → List TokenTree → Prop where
  | brace {opening closing : Span} {children rest : List TokenTree} {attrs : List Attribute}
      {items : List (Decorated AssociatedItem)}
      (body : AssociatedEntries (attr closing.startByte) (entry closing.startByte)
        (children.length + 1) true [] children attrs items) :
      OrderedAssociatedBodyPrefix attr entry (.group .brace opening closing children :: rest)
        ⟨opening, closing, attrs, items⟩ rest

/-- Member rule specialized to the existing visibility, identifier, type and
function delegates. No ordered member parser appears on the right. -/
public abbrev CheckedAssociatedMember (mode : AssociatedItemMode) (eofByte : Nat) :=
  AssociatedMemberPrefix
    (fun ts value rest => parseVisibilityPrefix ts = .ok (value, rest))
    (fun ts value rest => parseIdentPrefix eofByte ts = .ok (value, rest))
    (fun ts value rest => parseTyPrefix eofByte ts = .ok (value, rest))
    (fun ts value rest => parseAssociatedFnPrefix eofByte (mode == .traitDecl) ts = .ok (value, rest)) mode

/-- Group rule with the existing attribute parser and independent member rule. -/
public abbrev CheckedOrderedAssociatedBody (mode : AssociatedItemMode) :=
  OrderedAssociatedBodyPrefix (fun eof ts attr => parseAttributePrefix eof ts = .ok attr)
    (CheckedAssociatedMember mode)

end Silmaril.Languages.Rust.Grammar
