module

public import Silmaril.Languages.Rust.Attribute.Defs
public import Silmaril.Languages.Rust.Syntax.Defs
import Silmaril.Languages.Rust.Grammar.ItemSequence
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

/-- Parse file-leading inner attributes, then free functions each preceded by
zero or more outer attributes. Outer attributes must be followed by a function.
Inner attributes after an outer attribute or function are rejected. The
function grammar rejects attributes in parameters, signatures, and bodies.
The input follows the grouped `TokenStream` contract. -/
public def parseAttributedFileTrees (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic AttributedFile := do
  let (innerAttrs, items) ← ItemSequence.parse eofByte trees fun outerAttrs itemTrees => do
    let (item, rest) ← parseFnPrefix eofByte itemTrees
    return (⟨outerAttrs, item⟩, rest)
  return ⟨⟨0, eofByte⟩, innerAttrs, items⟩

/-- Parse a complete attributed file from a grouped Rust 2024 v1 stream. -/
public def parseAttributedFile (stream : TokenStream) : Except Diagnostic AttributedFile :=
  match stream.profile with
  | .rust2024V1 => parseAttributedFileTrees stream.eofByte stream.trees

end Grammar
end Silmaril.Languages.Rust
