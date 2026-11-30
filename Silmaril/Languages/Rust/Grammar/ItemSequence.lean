module

public import Silmaril.Languages.Rust.Attribute.Defs
import Silmaril.Languages.Rust.Grammar.Attribute

/-! # Attribute placement for sequences of file and module items -/

namespace Silmaril.Languages.Rust.Grammar.ItemSequence

private def exhausted (eofByte : Nat) (trees : List TokenTree) : Diagnostic :=
  ⟨.parse, .unsupported, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
    "parser recursion budget exhausted"⟩

private def contents {α : Type} (scope : String) (eofByte : Nat)
    (parseItem : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)) :
    Nat → List TokenTree → List Attribute → List Attribute → List α →
      Except Diagnostic (List Attribute × List α)
  | 0, trees, _, _, _ => .error (exhausted eofByte trees)
  | fuel + 1, trees, innerRev, outerRev, itemsRev => do
    match ← parseAttributePrefix eofByte trees with
    | some (attr, rest) =>
      match attr.style with
      | .inner _ =>
        if outerRev.isEmpty && itemsRev.isEmpty then
          contents scope eofByte parseItem fuel rest (attr :: innerRev) [] []
        else
          throw ⟨.parse, .unsupported, attr.span, none,
            "inner attributes are supported only at the beginning of a " ++ scope⟩
      | .outer => contents scope eofByte parseItem fuel rest innerRev (attr :: outerRev) itemsRev
    | none =>
      if trees.isEmpty && outerRev.isEmpty then
        return (innerRev.reverse, itemsRev.reverse)
      let (item, rest) ← parseItem outerRev.reverse trees
      contents scope eofByte parseItem fuel rest innerRev [] (item :: itemsRev)

/-- Parse leading inner attributes and a sequence of items. The supplied parser
takes each item's accumulated outer attributes in source order and must consume
at least one sibling tree on success. -/
public def parse {α : Type} (eofByte : Nat) (trees : List TokenTree)
    (parseItem : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)) :
    Except Diagnostic (List Attribute × List α) :=
  contents "file" eofByte parseItem (trees.length + 1) trees [] [] []

/-- Apply the same placement rules to the children of an inline module.
`eofByte` is the start of the closing brace. -/
public def parseModule {α : Type} (eofByte : Nat) (trees : List TokenTree)
    (parseItem : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)) :
    Except Diagnostic (List Attribute × List α) :=
  contents "module" eofByte parseItem (trees.length + 1) trees [] [] []

/-- Apply the same placement rules to the children of a trait or impl body. -/
public def parseAssociated {α : Type} (eofByte : Nat) (trees : List TokenTree)
    (parseItem : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)) :
    Except Diagnostic (List Attribute × List α) :=
  contents "trait or impl body" eofByte parseItem (trees.length + 1) trees [] [] []

private def outerAttrs (eofByte : Nat) :
    Nat → List TokenTree → List Attribute → Except Diagnostic (List Attribute × List TokenTree)
  | 0, trees, _ => .error (exhausted eofByte trees)
  | fuel + 1, trees, attrsRev => do
    match ← parseAttributePrefix eofByte trees with
    | none => return (attrsRev.reverse, trees)
    | some (attr, rest) =>
      match attr.style with
      | .outer => outerAttrs eofByte fuel rest (attr :: attrsRev)
      | .inner _ => throw ⟨.parse, .unsupported, attr.span, none, "expected an outer attribute"⟩

/-- Parse a prefix of outer attributes at a position that disallows inner attributes.
Each source-produced attribute originates in at least one byte before `eofByte`. -/
public def parseOuterAttrs (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (List Attribute × List TokenTree) :=
  outerAttrs eofByte (eofByte + 1) trees []

end Silmaril.Languages.Rust.Grammar.ItemSequence
