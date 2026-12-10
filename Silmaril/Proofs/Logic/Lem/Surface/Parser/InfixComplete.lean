module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem tail_stop {read p r x m} (hm : 0 < m) (hs : InfixStop ts j p) :
    Reads (infixTail read p r x m) ts j x j := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Reads,infixTail,run_bind_ok current_run]
    split
    · rename_i op he
      split
      · rename_i w a hf
        obtain ⟨s,ht⟩ := symbol_of_peek he
        rw [ite_eq_left (hs ⟨s,op⟩ w a ⟨ht,hf⟩)]
        rfl
      · rfl
    · rfl

private theorem left_compatible {w d op} (ho : OperatorAt ts j op w d) :
    ∀ op' w' a, OperatorAt ts j op' w' a →
      (if a then w'+1 else w') ≤ (if d then w+1 else w) := by
  intro op' w' a ht
  have he := Kind.sym.inj ((here_at ht.1).symm.trans (here_at ho.1))
  have hh := ht.2
  rw [he,ho.2] at hh
  cases hh
  exact Nat.le_refl _

private theorem right_stop {w d op} (ho : OperatorAt ts i op w d)
    (hs : ∀ op' w' a, OperatorAt ts j op' w' a → (if a then w'+1 else w') ≤ w) :
    InfixStop ts j (if d then w else w+1) := by
  intro op' w' a ht
  have he : w = w' → d = a := by
    intro e
    rw [(infix_tiers ho.2).2.2,(infix_tiers ht.2).2.2,e]
  have hh := hs _ _ _ ht
  cases d <;> cases a <;> simp_all <;> omega

private abbrev AppReader (ts : Array Token) (n : Nat) := ∀ i x j,
  ExprSyntax ts .app i x j → j-i ≤ n+1 → ApplicationEnd ts j → Reads (application (exprP n)) ts i x j

private abbrev RightReader (ts : Array Token) (n : Nat) := ∀ i x j,
  ExprSyntax ts .right i x j → j-i ≤ n+1 → ExprEnd ts j → Reads (rightExpr (exprP n 1 true)) ts i x j

-- A grammatical left subtree can be parsed with a weaker threshold p.
-- Instead of stopping at j it resumes the tail with x as accumulator.
-- If the next operator has the same power as the subtree, it must be
-- left-associative. An extending subtree requires a full stop.
private theorem infix_prefix {n q r x p a y k}
    (ih : NestedExpr ts (exprP n) n) (ha : AppReader ts n) (hr : RightReader ts n)
    (h : InfixSyntax ts (ExprSyntax ts .app) (ExprSyntax ts .right) q r i x j)
    (hn : j-i ≤ n+1) (hq : p ≤ q) (hallow : r = true → a = true)
    (he : ApplicationEnd ts j) (hs : r = true → InfixStop ts j 1)
    (hc : ∀ op w d, OperatorAt ts j op w d → (if d then w+1 else w) ≤ q)
    (ht : ∀ m, ts.size-j ≤ m → Reads (infixTail (exprP n) p a x m) ts j y k) :
    Reads (exprP (n+1) p a) ts i y k := by
  induction h with
  | app hx =>
    simp only [Reads,exprP,run_bind_ok rightStart_eq, field_not_right (expr_first hx),Bool.and_false,
      Bool.false_eq_true,↓reduceIte,run_bind_ok (ha _ _ _ hx hn he),run_bind_ok remaining_run]
    exact ht _ (Nat.le_refl _)
  | ext hx =>
    have hf := hs rfl
    have hj := delimited_bound he
    have hs' : InfixStop ts _ p := fun _ _ _ ho =>
      (Nat.not_lt_of_ge (infix_tiers ho.2).1 (hf _ _ _ ho)).elim
    obtain ⟨rfl,rfl⟩ := (ht _ (Nat.le_refl _)).unique (tail_stop (by omega) hs')
    have hb : RightFirst (here ts _) = true := expr_first hx
    rw [Reads,exprP,run_bind_ok rightStart_eq,hb,hallow rfl]
    exact hr _ _ _ hx hn ⟨he,hf⟩
  | @bin q r i j l op w d x z ho hw hx hz left _ =>
    have hi := (expr_covers (.op hx)).1
    have hj := (expr_covers (.op hz)).1
    have hbound := delimited_bound he
    have hq' : p ≤ (if d then w+1 else w) := by split <;> omega
    refine left (by omega) hq' (by simp) (operator_end ho) (by simp) (left_compatible ho) ?_
    intro m hm
    cases m with
    | zero => omega
    | succ m =>
      have hs' := right_stop ho (fun _ _ _ hh => Nat.le_trans (hc _ _ _ hh) hw)
      have hv := ih _ _ _ _ _ (.op hz) (by omega) (a && !op.val.startsWith ">=")
        (by simp only [Bool.and_eq_true]; exact fun h => ⟨hallow h.1,h.2⟩) he hs'
        (fun h => hs (Bool.and_eq_true_iff.mp h).1)
      obtain ⟨g,hg⟩ := ho.1
      simp only [Reads,infixTail,run_bind_ok current_run,hg,Option.getD_some,ho.2,
        show ¬ w < p by omega,↓reduceIte,run_bind_ok next_run,run_bind_ok hv]
      exact ht m (by omega)

private theorem infix_read {n} (ih : NestedExpr ts (exprP n) n)
    (ha : AppReader ts n) (hr : RightReader ts n) : NestedExpr ts (exprP (n+1)) (n+1) := by
  intro p r i x j h hn a hh he hs hf
  cases h with
  | op h =>
    refine infix_prefix ih ha hr h hn (Nat.le_refl p) hh he hf ?_ ?_
    · intro _ _ _ ho; have := hs _ _ _ ho; split <;> omega
    · intro m hm; exact tail_stop (by have := delimited_bound he; omega) hs

end Silmaril.Proofs.Logic.Lem.Surface.Parser
