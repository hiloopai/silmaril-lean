module

public import Silmaril.Logic.Isabelle.Logics.LK0.Syntax.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Syntax.Coding
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Syntax.Substitution

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0.Expr

variable {t : Kind} {k m : ℕ} (M : Model)

theorem number_injective : Function.Injective (@number t k) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.expr_injective

theorem inst_shift (e : Expr t k) (a : Term k) : e.shift.inst a = e :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.inst_shift e a

theorem inst_new (p : Formula (k + 1)) :
    (p.rename (Institution.Examples.UFOL.liftRename Fin.succ)).inst (.var 0) = p :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.inst_new p

theorem eval_rename (e : Expr t k) (σ : Fin k → Fin m) (ρ : Fin m → M.carrier) :
    (e.rename σ).eval M ρ = e.eval M (ρ ∘ σ) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.eval_rename M e σ ρ

theorem eval_shift (e : Expr t k) (ρ : Fin k → M.carrier) (x : M.carrier) :
    e.shift.eval M (Fin.cons x ρ) = e.eval M ρ :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.eval_shift M e ρ x

theorem eval_subst (e : Expr t k) (σ : Fin k → Term m) (ρ : Fin m → M.carrier) :
    (e.subst σ).eval M ρ = e.eval M (fun i => (σ i).eval M ρ) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.eval_subst M e σ ρ

theorem eval_inst (e : Expr t (k + 1)) (a : Term k) (ρ : Fin k → M.carrier) :
    (e.inst a).eval M ρ = e.eval M (Fin.cons (a.eval M ρ) ρ) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.eval_inst M e a ρ

theorem describe_spec (p : M.carrier → Prop) (h : ∃! x, p x) :
    p (describe M p) := by
  unfold describe
  rw [dite_eq_left h]
  exact h.choose_spec.1

theorem classicalValuation (ρ : Fin k → M.carrier) :
    ClassicalValuation (ops k) (eval M ρ) :=
  ⟨id, fun _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl⟩

end Silmaril.Logic.Isabelle.Logics.LK0.Expr
