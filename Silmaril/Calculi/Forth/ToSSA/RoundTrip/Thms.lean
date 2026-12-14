module

public import Silmaril.Calculi.Forth.ToSSA.RoundTrip.Defs
public import Silmaril.Calculi.Forth.ToSSA.Thms
public import Silmaril.Calculi.Forth.Control.Thms
import Silmaril.Proofs.Calculi.Forth.ToSSA.RoundTrip

/-! # Successful Forth executions through both λSSA compilers -/

public section
namespace Silmaril.Calculi.Forth.ToSSA

open Typed Isotope Isotope.LambdaSSA.Semantics

variable {A N P T Φ : Type} {S : Spec A P T}
  {op : Erasure.Primitive (Except Fault) Φ A}

/-- For any positional term, a successful erased result is precisely
a derivation by λSSA's big-step rules on the graph of successful replies. -/
theorem term_success_iff (env : Env A) (e : LambdaSSA.Tm Φ) (v : Value A) :
    Tm.Eval (succeeds op) env e () v () ↔
      Erasure.term (.error .invalidOperand) op env e = .ok v :=
  Proofs.term_success_iff env e v

theorem partial_exact (env : Env A) :
    Control.Exact (Effects.graph (Control.handler env (partialOp op))) env (succeeds op) :=
  Proofs.partial_exact env

variable {M : Machine A N P} {ws : Code A N P} {i o : Shape T}
  {h : Handler S (Except Fault)} {instr : Erasure.Primitive (Except Fault) (Op S) A}

/-- Compare the two independent operational semantics at every possible target value. -/
theorem ssa_eval_iff (f : Finite S M.dict ws i o) (hm : ModelsExcept M h)
    (compat : Compatible M.test h instr) (x : Stack S i) (env : Env A) (he : env 0 = encode x)
    (v : Value A) :
    Tm.Eval (succeeds instr) env (compile f) () v () ↔
      ∃ ys, Eval M ⟨ws, x.val, []⟩ (.ok ys) ∧ v = pack ys :=
  Proofs.ssa_eval_iff f hm compat x env he v

/-- Characterize every successful store after both translations, including
the exit label and an arbitrary suffix of the reverse compiler's stack. -/
theorem roundTrip_iff (f : Finite S M.dict ws i o) (hm : ModelsExcept M h)
    (compat : Compatible M.test h instr) (x : Stack S i) {env : Env A} {rel}
    (hr : Control.Exact rel env (succeeds instr)) (xs : List (Control.Cell A)) (out : Control.Store A Unit) :
    Effects.Exec Control.rules rel (.start (roundTrip f) (.val (encode x) :: xs) ()) (.ok out) ↔
      ∃ ys, Eval M ⟨ws, x.val, []⟩ (.ok ys) ∧ out = ⟨.jump 0 (pack ys) :: xs, ()⟩ :=
  Proofs.roundTrip_iff f hm compat x hr xs out

/-- The executable handler may report a different fault. Successful
results agree without requiring the same fuel on both machines. -/
theorem roundTrip_run_iff (f : Finite S M.dict ws i o) (hm : ModelsExcept M h)
    (compat : Compatible M.test h instr) (x : Stack S i) (env : Env A)
    (xs : List (Control.Cell A)) (out : Control.Store A Unit) :
    (∃ fuel, Effects.run Control.rules (Control.handler env (partialOp instr)) fuel
      (.start (roundTrip f) (.val (encode x) :: xs) ()) = .inl (.ok out)) ↔
      ∃ ys, Eval M ⟨ws, x.val, []⟩ (.ok ys) ∧ out = ⟨.jump 0 (pack ys) :: xs, ()⟩ :=
  (Control.executable _ _).trans (roundTrip_iff f hm compat x (partial_exact env) xs out)

end Silmaril.Calculi.Forth.ToSSA
