module

public import Silmaril.Logic.Isabelle.Logics.FOL.Semantics.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Semantics.Basic

/-! # Soundness, substitution, and the comparison with UFOL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

open Institution.Examples
universe u
variable (M : Model) {k m : ℕ}

theorem eval_rename (η : Fin m → M.carrier) (ρ : Fin k → Fin m) (t : Term k) :
    eval M η (t.rename ρ) = eval M (η ∘ ρ) t :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.eval_rename M η ρ t

theorem eval_shift (η : Fin k → M.carrier) (x : M.carrier) (t : Term k) :
    eval M (Fin.cons x η) t.shift = eval M η t :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.eval_shift M η x t

theorem eval_subst (η : Fin m → M.carrier) (σ : Fin k → Term m) (t : Term k) :
    eval M η (t.subst σ) = eval M (fun i => eval M η (σ i)) t :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.eval_subst M η σ t

theorem holds_subst (η : Fin m → M.carrier) (σ : Fin k → Term m) (P : Formula k) :
    holds M η (P.subst σ) ↔ holds M (fun i => eval M η (σ i)) P :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.holds_subst M η σ P

theorem holds_shift (η : Fin k → M.carrier) (x : M.carrier) (P : Formula k) :
    holds M (Fin.cons x η) P.shift ↔ holds M η P :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.holds_shift M η x P

theorem holds_inst (η : Fin k → M.carrier) (P : Formula (k + 1)) (t : Term k) :
    holds M η (P.inst t) ↔ holds M (Fin.cons (eval M η t) η) P :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.holds_inst M η P t

theorem eval_ufol (N : UFOL.Structure signature) (η : Fin k → N.carrier) (t : Term k) :
    eval (models N) η t = t.eval N η :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.eval_ufol N η t

theorem holds_toUFOL (N : UFOL.Structure signature) (η : Fin k → N.carrier) (P : Formula k) :
    P.toUFOL.Holds N η ↔ holds (models N) η P :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.holds_toUFOL N η P

theorem holds_ofUFOL (N : UFOL.Structure signature) (η : Fin k → N.carrier)
    (P : UFOL.Formula signature k) :
    holds (models N) η (Formula.ofUFOL P) ↔ P.Holds N η :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.holds_ofUFOL N η P

theorem validIn_toUFOL (N : UFOL.Structure signature) (j : Seq) :
    j.toUFOL.ValidIn N ↔ j.ValidIn (models N) :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.validIn_toUFOL N j

theorem locallySound : system.LocallySound Seq.ValidIn.{u} :=
  Proofs.Logic.Isabelle.Logics.FOL.Semantics.locallySound

end Silmaril.Logic.Isabelle.Logics.FOL
