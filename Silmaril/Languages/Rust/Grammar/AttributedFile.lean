module

public import Silmaril.Languages.Rust.Attribute.Defs
public import Silmaril.Languages.Rust.Syntax.Defs
import Silmaril.Languages.Rust.Grammar.Attribute
import Silmaril.Languages.Rust.Grammar.Defs

/-! # Attributes on files and free functions in the Rust 2024 fragment -/

namespace Silmaril.Languages.Rust

/-- A free function and its preceding outer attributes in source order.
The function's own span starts at `fn`. -/
public structure AttributedFnItem where
  outerAttrs : List Attribute
  item : FnItem

/-- A full source file, with its leading inner attributes and free functions
in source order. The file span covers the whole source, including trivia. -/
public structure AttributedFile where
  span : Span
  innerAttrs : List Attribute
  items : List AttributedFnItem

namespace Grammar

private def attributedContents (eofByte : Nat) :
    Nat → List TokenTree → List Attribute → List Attribute → List AttributedFnItem →
      Except Diagnostic AttributedFile
  | 0, trees, _, _, _ =>
    .error ⟨.parse, .unsupported, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
      "parser recursion budget exhausted"⟩
  | fuel + 1, trees, innerRev, outerRev, itemsRev => do
    match ← parseAttributePrefix eofByte trees with
    | some (attr, rest) =>
      match attr.style with
      | .inner _ =>
        if outerRev.isEmpty && itemsRev.isEmpty then
          attributedContents eofByte fuel rest (attr :: innerRev) [] []
        else
          throw ⟨.parse, .unsupported, attr.span, none,
            "inner attributes are supported only at the beginning of a file"⟩
      | .outer => attributedContents eofByte fuel rest innerRev (attr :: outerRev) itemsRev
    | none =>
      if trees.isEmpty && outerRev.isEmpty then
        return ⟨⟨0, eofByte⟩, innerRev.reverse, itemsRev.reverse⟩
      let (item, rest) ← parseFnPrefix eofByte trees
      attributedContents eofByte fuel rest innerRev [] (⟨outerRev.reverse, item⟩ :: itemsRev)

/-- Parse file-leading inner attributes, then free functions each preceded by
zero or more outer attributes. Outer attributes must be followed by a function.
Inner attributes after an outer attribute or function are rejected. The
function grammar rejects attributes in parameters, signatures, and bodies.
The input follows the grouped `TokenStream` contract. -/
public def parseAttributedFileTrees (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic AttributedFile :=
  attributedContents eofByte (trees.length + 1) trees [] [] []

/-- Parse a complete attributed file from a grouped Rust 2024 v1 stream. -/
public def parseAttributedFile (stream : TokenStream) : Except Diagnostic AttributedFile :=
  match stream.profile with
  | .rust2024V1 => parseAttributedFileTrees stream.eofByte stream.trees

end Grammar
end Silmaril.Languages.Rust
