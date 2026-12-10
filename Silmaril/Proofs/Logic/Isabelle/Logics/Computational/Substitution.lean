module

public import Silmaril.Logic.Isabelle.Logics.Computational.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.Computational

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Isabelle.Logics.Computational

variable {k m : ℕ} {S : Type} [Countable S]

theorem sub_shift (t u : FOL.Term k) : t.shift.subst (Fin.cases u UFOL.Term.var) = t := by
  induction t with
  | var => simp [UFOL.Term.rename, UFOL.Term.subst]
  | app s a h => exact congrArg (UFOL.Term.app s) (funext h)

theorem sub_con (s : S) (σ : Fin k → FOL.Term m) : (con s).subst σ = con s := by
  unfold con
  rw [UFOL.Term.subst]
  exact congrArg (UFOL.Term.app _) (funext fun i => Fin.elim0 i)

theorem sub_binary (s : S) (x y : FOL.Term k) (σ : Fin k → FOL.Term m) :
    (binary s x y).subst σ = binary s (x.subst σ) (y.subst σ) := by
  unfold binary
  rw [UFOL.Term.subst]
  congr 1
  funext i
  split <;> rfl

theorem sub_rel (s : S) (x y : FOL.Term k) (σ : Fin k → FOL.Term m) :
    (rel s x y).subst σ = rel s (x.subst σ) (y.subst σ) := by
  unfold rel
  rw [FOL.Formula.subst]
  congr 1
  funext i
  split <;> rfl

end Silmaril.Proofs.Logic.Isabelle.Logics.Computational
