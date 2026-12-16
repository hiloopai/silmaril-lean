module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Defs

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace Proofs
variable (m : Mode) (l : Layout) (ts : List Nat) (g : Guest) (t : TempEnv)
set_option maxHeartbeats 4000000
mutual
theorem expression (e : Raw.Expr) (k : Code) (s : State) (x : Stack) :
    run m l ts (expr e k) g t s x = (do
      let (w,v,u) ← evalExpr m l g t s e
      run m l ts k g t u ([(w,v)] :: x)) := by
  cases e <;> simp only [expr, evalExpr, run]
  case' op n es => rw [expressions es]
  case' ccall n w es => rw [expressions es]
  case' load en w a => simp only [expression a]
  case' ite c a b => simp only [expression c, run, expression a, expression b]
  all_goals simp only [run, bind, Except.bind, pure, Except.pure, throw, throwThe]
  all_goals repeat' first | rfl | contradiction | simp_all only | split
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp_wf; omega

theorem expressions (es : List Raw.Expr) (k : Code) (s : State) (x : Stack) :
    run m l ts (args es k) g t s x = (do
      let (vs,u) ← evalExprList m l g t s es
      run m l ts k g t u (vs :: x)) := by
  cases es <;> simp only [args, evalExprList, run]
  case' cons a as => simp only [expression a, expressions as]
  all_goals simp only [run, bind, Except.bind, pure, Except.pure]
  all_goals repeat' first | rfl | contradiction | simp_all only | split
termination_by sizeOf es
decreasing_by all_goals subst_vars; simp_wf; omega
end

theorem statements (ss : List Raw.Stmt) (k : Code) (s : State) :
    run m l ts (body ss k) g t s [] = (do
      match ← execStmts m l ts ss g t s with
      | .inr f => return f
      | .inl (h,u,v) => run m l ts k h u v []) := by
  induction ss generalizing g t s with
  | nil => rfl
  | cons a ss ih =>
    cases a
    case' exit => cases ss
    all_goals simp only [body, execStmts, expression, run, ih, bind, Except.bind, pure, Except.pure]
    all_goals repeat' first | rfl | contradiction | simp_all only [expression, run, bind, Except.bind] | split

theorem block (b : Raw.Block) (s : State) :
    run m l b.types (code b) g [] s [] = execBlock m l b g s := by
  simp only [code, execBlock, Id.run, pure, checkRetTemps, bind, Except.bind]
  repeat' first | rfl | contradiction | simp_all only [statements, run, bind, Except.bind] | split
