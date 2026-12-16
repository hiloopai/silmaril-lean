module

public import Silmaril.SSA.SSAParameters.Evaluation.Defs
import Silmaril.Proofs.SSA.SSAParameters.Evaluation

/-! Scoping and adequacy of the saved environment at every evaluation depth. -/

public section

namespace SSA.Parameters.Higher.Program

variable {B C : Type} (P : Program B C) {D : B → Option B} {d : Nat}

/-- Decide lexical layout on the finite reference-reachable graph. -/
theorem check_iff [Fintype B] [DecidableEq B] (hr : ∀ b, P.flow.Reach (some b)) :
    P.check = true ↔ ∃ D, P.Layout D :=
  Proofs.check_iff P hr

/-- Every parameter needed at closure creation is in lexical scope. -/
theorem available (h : P.Layout D) {n : Option B} {e : Expr B C 0} (he : P.body n = some e)
    {x : Option B} (hx : x ∈ P.support e) : x = n ∨ Ord.Flow.SAnc D x n :=
  Proofs.available P h he hx

variable [∀ n x, Decidable (x ∈ P.flow.live n)]

/-- Agreement on FV suffices even if the result is itself a function. -/
theorem eval_congr (m : Nat) (ρ σ : P.Env) (locals : Fin d → Value P) (e : Expr B C d)
    (h : Set.EqOn ρ σ (P.support e)) : P.eval m ρ locals e = P.eval m σ locals e :=
  Proofs.eval_congr P m ρ σ locals e h

/-- Resumption agrees with any full environment supplying the argument and captured names. -/
theorem eval_body (m : Nat) {b : B} {t : Expr B C 0} (he : P.body (some b) = some t)
    (saved : {x // x ∈ P.flow.live (some b)} → Value P) (arg : Value P) (ρ : P.Env)
    (hp : ρ (some b) = arg) (hs : ∀ x, ρ x.val = saved x) :
    P.eval m (P.resume saved arg) Fin.elim0 t = P.eval m ρ Fin.elim0 t :=
  Proofs.eval_body P m he saved arg ρ hp hs

/-- At a closed main, only its parameter matters. -/
theorem run_eq (h : P.flow.live none = ∅) (m : Nat) {t : Expr B C 0} (he : P.body none = some t)
    (ρ : P.Env) : P.run m (ρ none) = P.eval m ρ Fin.elim0 t :=
  Proofs.run_eq P h m he ρ

/-- One call resumes the callee's captured environment. -/
theorem eval_app {m : Nat} {ρ : P.Env} {locals : Fin d → Value P} {f a : Expr B C d}
    {b : B} {saved : {x // x ∈ P.flow.live (some b)} → Value P} {v : Value P}
    {body : Expr B C 0} (hf : P.eval m ρ locals f = some (.closure b saved))
    (ha : P.eval m ρ locals a = some v) (hb : P.body (some b) = some body) :
    P.eval (m + 1) ρ locals (.app f a) = P.eval m (P.resume saved v) Fin.elim0 body := by
  simp only [eval, hf, ha, hb, Option.bind_eq_bind, Option.bind_some]

end SSA.Parameters.Higher.Program
