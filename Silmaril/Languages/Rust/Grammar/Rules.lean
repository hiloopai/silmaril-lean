module

public import Silmaril.Languages.Rust.Grammar.Words
public import Silmaril.Languages.Rust.Syntax.Defs

/-! # Shared rules of the Rust 2024 v1 token grammar -/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- The two source productions share segments and separators. Only a type
path may omit the turbofish before angle arguments. -/
inductive PathContext where
  | expr
  | ty
  deriving DecidableEq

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
