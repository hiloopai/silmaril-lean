module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprComplete

/-! # Lem expression completeness at explicit boundaries -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat}

theorem ExprEnd.symbol {s} (ht : SymbolAt ts j s)
    (hf : s ∉ applicationContinuations) (hi : infixInfo s = none) : ExprEnd ts j :=
  Proofs.Logic.Lem.Surface.Parser.expr_end_symbol ht hf hi

theorem ExprEnd.eof {s} (ht : At ts j .eof s) : ExprEnd ts j :=
  Proofs.Logic.Lem.Surface.Parser.expr_end_eof ht

/-- Without bare right-extending forms the suffix may start with a weaker
operator. With them, a body can consume operators from every tier. -/
theorem exprP_complete {p r x n} (h : ExprSyntax ts (.op p r) i x j) (hn : j-i ≤ n)
    (ha : ApplicationEnd ts j) (hs : InfixStop ts j p) (hr : r = true → InfixStop ts j 1) :
    Reads (exprP n p r) ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.exprP_complete h hn ha hs hr

theorem expr_complete {x} (h : ExprSyntax ts .full i x j) (hf : ExprEnd ts j) : Reads expr ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.expr_complete h hf

theorem fieldArgs_complete {xs} (h : Series Eq (ExprSyntax ts .field) i xs j) (hf : ApplicationEnd ts j) :
    Reads fieldArgs ts i xs j :=
  Proofs.Logic.Lem.Surface.Parser.fieldArgs_complete h hf

theorem expr_iff {x} (hf : ExprEnd ts j) : Reads expr ts i x j ↔ ExprSyntax ts .full i x j :=
  ⟨fun h => (expr_sound h).2.1, fun h => expr_complete h hf⟩

theorem expr_whole_iff {filename source x} (hl : tokenize filename source = .ok ts) :
    Reads expr ts 0 x (ts.size-1) ↔ ExprSyntax ts .full 0 x (ts.size-1) := by
  obtain ⟨_,ht,_⟩ := last_eof (tokenize_stream hl)
  exact expr_iff (.eof ht)

theorem binding_expr_iff {flag b} (hf : ExprEnd ts j) :
    Reads (binding flag expr) ts i b j ↔ BindingSyntax ts (ExprSyntax ts .full) flag i b j :=
  ⟨fun h => (binding_expr_sound h).2, fun h => binding_complete h (fun _ _ _ he => expr_complete he hf)⟩

end Silmaril.Logic.Lem.Surface.Parser
