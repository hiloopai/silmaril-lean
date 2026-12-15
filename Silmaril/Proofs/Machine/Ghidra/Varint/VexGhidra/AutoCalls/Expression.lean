module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Defs

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex Calls
variable (l : Codec.Layout) (ts ks : List Nat) (g : Guest) (t : TempEnv)

theorem cons (i : AutoVP.Inst) (xs : AutoVP.Code) (k : AutoCalls.Code) :
    lift (i :: xs) k = .inl i :: lift xs k := rfl

set_option maxHeartbeats 4000000

theorem mapped {α β : Type} (a : Except Fault α) (f : α → Except Fault β) :
    (a >>= f).mapError Error.vex = (a.mapError Error.vex >>= fun x => (f x).mapError Error.vex) := by
  cases a <;> rfl

theorem mappedIf {α : Type} (p : Prop) [Decidable p] (x y : Except Fault α) :
    (if p then x else y).mapError Error.vex =
    if p then x.mapError Error.vex else y.mapError Error.vex := by split <;> rfl

mutual
theorem expr (e : Raw.Expr) (c : AutoVP.Code) (k : AutoCalls.Code)
    (s : Codec.State) (x : AutoVP.Stack) :
    AutoCalls.run l ts ks (lift (AutoVP.expr e c) k) g t s x = (do
      let (w,v,u) ← (evalExpr .withMemory l g t s e).mapError Error.vex
      AutoCalls.run l ts ks (lift c k) g t u ([(w,v)] :: x)) := by
  cases e <;> simp only [AutoVP.expr, evalExpr, cons, AutoCalls.run]
  case' op n es => rw [args es]
  case' ccall n w es => rw [args es]
  case' load en w a => simp only [expr a]
  case' ite c a b => simp only [expr c, cons, AutoCalls.run, expr a, expr b]
  all_goals try simp only [mapped, mappedIf, bind_assoc]
  all_goals simp only [cons, AutoCalls.run, bind, Except.bind, Except.mapError, pure,
    Except.pure, throw, throwThe]
  all_goals repeat' first | rfl | contradiction | simp_all only | split
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp_wf; omega

theorem args (es : List Raw.Expr) (c : AutoVP.Code) (k : AutoCalls.Code)
    (s : Codec.State) (x : AutoVP.Stack) :
    AutoCalls.run l ts ks (lift (AutoVP.args es c) k) g t s x = (do
      let (vs,u) ← (evalExprList .withMemory l g t s es).mapError Error.vex
      AutoCalls.run l ts ks (lift c k) g t u (vs :: x)) := by
  cases es <;> simp only [AutoVP.args, evalExprList, cons, AutoCalls.run]
  case' cons a as => simp only [expr a, args as]
  all_goals try simp only [mapped, bind_assoc]
  all_goals simp only [cons, AutoCalls.run, bind, Except.bind, Except.mapError, pure, Except.pure]
  all_goals repeat' first | rfl | contradiction | simp_all only | split
termination_by sizeOf es
decreasing_by all_goals subst_vars; simp_wf; omega
end

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
