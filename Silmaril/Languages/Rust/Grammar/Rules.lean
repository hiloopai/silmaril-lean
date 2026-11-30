module

public import Silmaril.Languages.Rust.Syntax.Defs

/-! # Shared rules of the Rust 2024 v1 token grammar -/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- Rust 2024 strict and reserved keywords. Weak keywords are contextual. -/
def isRust2024Reserved (text : String) : Bool :=
  ["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn",
   "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
   "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
   "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do",
   "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try",
   "gen"].contains text

/-- Remove a written `r#` prefix from a grouped word. -/
def rawIdentText (spelling : String) : Option String :=
  match spelling.toList with
  | 'r' :: '#' :: name => some (String.ofList name)
  | _ => none

/-- Path keywords that cannot be used even as raw identifiers. -/
def isForbiddenRawIdent (text : String) : Bool :=
  ["crate", "self", "Self", "super"].contains text

/-- An operand at prefix or tighter precedence cannot be a bare assignment.
A parenthesized assignment is still an operand at this precedence. -/
def IsNonAssignment : Expr → Prop
  | .assign .. => False
  | _ => True

/-- Along the unparenthesized assignment spine from the root, every left
operand is at prefix or tighter precedence. Parentheses end the spine. -/
inductive RightAssociated : Expr → Prop where
  | operand {expr : Expr} : IsNonAssignment expr → RightAssociated expr
  | assign {span : Span} {lhs rhs : Expr} :
      IsNonAssignment lhs → RightAssociated rhs → RightAssociated (.assign span lhs rhs)

end Silmaril.Languages.Rust.Grammar
