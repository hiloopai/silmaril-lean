module

public import Silmaril.Languages.Rust.Syntax.Items

/-! # Module bodies over grouped Rust tokens -/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- The module body production after the name, with the exact remaining sibling
trees. The inline premise describes the contents of the single brace group. -/
inductive ModuleBodyPrefix {α : Type}
    (Contents : Nat → List TokenTree → List Attribute → List (Decorated α) → Prop) :
    List TokenTree → ModuleBody α → List TokenTree → Prop where
  | declaration {semiSpan : Span} {spacing : Spacing} {rest : List TokenTree} :
      ModuleBodyPrefix Contents (.leaf semiSpan (.punct ';' spacing) :: rest)
        (.declaration semiSpan) rest
  | inline {openSpan closeSpan : Span} {children rest : List TokenTree}
      {attrs : List Attribute} {items : List (Decorated α)}
      (body : Contents closeSpan.startByte children attrs items) :
      ModuleBodyPrefix Contents (.group .brace openSpan closeSpan children :: rest)
        (.inline openSpan closeSpan attrs items) rest

/-- Read either a declaration semicolon or an inline body. Only the inline
form calls the supplied contents parser, with the closing brace as its EOF. -/
def parseModuleBodyPrefix {α : Type} (eofByte : Nat)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated α)))
    (trees : List TokenTree) : Except Diagnostic (ModuleBody α × List TokenTree) := do
  match trees with
  | .leaf semiSpan (.punct ';' _) :: rest => return (.declaration semiSpan, rest)
  | .group .brace openSpan closeSpan children :: rest =>
    let (innerAttrs, items) ← parseContents closeSpan.startByte children
    return (.inline openSpan closeSpan innerAttrs items, rest)
  | _ => throw ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
      "expected module body braces or ;"⟩

end Silmaril.Languages.Rust.Grammar
