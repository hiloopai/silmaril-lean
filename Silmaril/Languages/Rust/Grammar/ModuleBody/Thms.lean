module

public import Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.ModuleBody

public section

namespace Silmaril.Languages.Rust.Grammar

/-- The executable module body production corresponds to the declarative
choice of semicolon or brace group, with exactly the same AST and sibling
suffix, given correspondence for the supplied inline contents parser. -/
theorem parseModuleBodyPrefix_iff {α : Type} {eofByte : Nat}
    {parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated α))}
    {Contents : Nat → List TokenTree → List Attribute → List (Decorated α) → Prop}
    {trees rest : List TokenTree} {body : ModuleBody α}
    (hContents : ∀ eof children attrs items,
      parseContents eof children = .ok (attrs, items) ↔ Contents eof children attrs items) :
    parseModuleBodyPrefix eofByte parseContents trees = .ok (body, rest) ↔
      ModuleBodyPrefix Contents trees body rest :=
  Proofs.Languages.Rust.Grammar.parseModuleBodyPrefix_iff hContents

end Silmaril.Languages.Rust.Grammar
