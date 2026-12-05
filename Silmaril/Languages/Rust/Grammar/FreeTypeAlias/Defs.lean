module

public import Silmaril.Languages.Rust.Syntax.FreeTypeAlias.Defs
public import Silmaril.Languages.Rust.Grammar.Defs

namespace Silmaril.Languages.Rust.Grammar

private def expectedAlias (eof : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eof, eof⟩ TokenTree.span, none, "expected " ++ what⟩

/-- Read the tail after an already committed unraw `type` keyword. The name
and RHS use the unchanged identifier and type delegates. -/
public def parseFreeTypeAliasTail (eof : Nat) (keyword : Span) (trees : List TokenTree) :
    Except Diagnostic (FreeTypeAlias × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eof trees
  let .leaf eq (.punct '=' _) :: afterEq := rest | throw (expectedAlias eof rest "=")
  let (rhs, rest) ← parseTyPrefix eof afterEq
  let .leaf semi (.punct ';' _) :: suffix := rest | throw (expectedAlias eof rest ";")
  return (⟨keyword, name, eq, rhs, semi⟩, suffix)

/-- The exact alias production after `type`. Written punctuation and suffix
are constructor indices, with only the existing name and RHS reads delegated. -/
public inductive FreeTypeAliasTail (eof : Nat) (keyword : Span) :
    List TokenTree → FreeTypeAlias → List TokenTree → Prop where
  | alias {trees afterEq suffix : List TokenTree} {eq semi : Span} {eqSpace semiSpace : Spacing}
      {name : Ident} {rhs : Ty}
      (ident : parseIdentPrefix eof trees = .ok (name, .leaf eq (.punct '=' eqSpace) :: afterEq))
      (body : parseTyPrefix eof afterEq = .ok (rhs, .leaf semi (.punct ';' semiSpace) :: suffix)) :
      FreeTypeAliasTail eof keyword trees ⟨keyword, name, eq, rhs, semi⟩ suffix

end Silmaril.Languages.Rust.Grammar
