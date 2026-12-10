module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Infix
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions

/-! # Expression grammar, association and source intervals -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

/-- Each precedence tier has a single associativity, even with mixed operators. -/
theorem infix_tiers {op p r} (h : infixInfo op = some (p,r)) :
    1 ≤ p ∧ p ≤ 9 ∧ r = (![4,7,8].contains p) :=
  Proofs.Logic.Lem.Surface.Parser.infix_tiers h

theorem ExprSyntax.covers {lev x} (h : ExprSyntax ts lev i x j) : Covers ts i j x.span :=
  Proofs.Logic.Lem.Surface.Parser.expr_covers h

/-- Any success yields a located derivation and leaves no infix operator at the cursor. -/
theorem expr_sound {x} (h : expr.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ ExprSyntax ts .full i x u.index ∧ InfixStop ts u.index 1 :=
  Proofs.Logic.Lem.Surface.Parser.expr_sound h

theorem fieldArgs_sound {xs} (h : fieldArgs.run ⟨ts,i⟩ = .ok (xs,u)) :
    u.tokens = ts ∧ Series Eq (ExprSyntax ts .field) i xs u.index :=
  Proofs.Logic.Lem.Surface.Parser.fieldArgs_sound h

/-- Both kinds of binding now use the concrete expression grammar. -/
theorem binding_expr_sound {recFlag b} (h : (binding recFlag expr).run ⟨ts,i⟩ = .ok (b,u)) :
    u.tokens = ts ∧ BindingSyntax ts (ExprSyntax ts .full) recFlag i b u.index :=
  binding_sound (fun _ _ _ he => ⟨(expr_sound he).1,(expr_sound he).2.1⟩) h

end Silmaril.Logic.Lem.Surface.Parser
