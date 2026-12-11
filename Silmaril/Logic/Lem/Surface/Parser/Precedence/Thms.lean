module

public import Silmaril.Logic.Lem.Surface.Parser.Precedence.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Precedence

/-! # Correspondence between the two Lem infix grammars -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser.Precedence
open Lexer

theorem terminal_spec {s t} (h : terminal? s = some t) :
    let a := t.operands
    infixInfo s = some (a.level, a.right == a.level) ∧
      a.extending = !s.startsWith ">=" ∧ (t = .ColonColon ↔ s = "::") :=
  Proofs.terminal_spec h

theorem exists_terminal {op : Name} {w r} (h : infixInfo op.val = some (w,r)) :
    ∃ t, terminal? op.val = some t := Proofs.exists_terminal h

variable {ts : Array Token} {i j : Nat} {x : Expr}

/-- Arbitrary application and right-atomic leaves. Records use level 5
and forbid a bare right-atomic leaf. A full expression admits either kind. -/
theorem tiers {app ext p r} (lo : 1 ≤ p) (hi : p ≤ 10) :
    InfixSyntax ts app ext p r i x j ↔
      ∃ e, (e = true → r = true) ∧ Derives productions ts app ext p e i x j :=
  Proofs.tiers lo hi

theorem expression : ExprSyntax ts .full i x j ↔ Expression productions ts i x j :=
  Proofs.expression

/-- The ordinary reader produces exactly the located trees derivable
at this boundary. An extracted grammar can be substituted by equality. -/
theorem reads_iff (h : ExprEnd ts j) : Reads expr ts i x j ↔ Expression productions ts i x j :=
  (expr_iff h).trans expression

theorem whole_iff {filename src} (h : tokenize filename src = .ok ts) :
    Reads expr ts 0 x (ts.size-1) ↔ Expression productions ts 0 x (ts.size-1) :=
  (expr_whole_iff h).trans expression

theorem unique {y k} (h : Expression productions ts i x j) (hj : ExprEnd ts j)
    (h' : Expression productions ts i y k) (hk : ExprEnd ts k) : x = y ∧ j = k :=
  Reads.unique ((reads_iff hj).mpr h) ((reads_iff hk).mpr h')

end Silmaril.Logic.Lem.Surface.Parser.Precedence
