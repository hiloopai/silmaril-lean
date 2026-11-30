module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
public import Silmaril.Logic.Reduction.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Basic
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Tseitin

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification

variable {U : Type} {A : Uflia.Signature U} {Γ : Uflia.Problem A} {test : Option (AtomTest A)}
variable {M : Uflia.Model A} {τ : Assignment}

/-- The extension leaves every theory variable unchanged. -/
theorem Skeleton.extend_atoms (s : Skeleton A) (τ : Assignment) (i : s.atoms.Index) :
    s.extend τ (i.val + 1) = τ (i.val + 1) :=
  Proofs.extend_atoms s τ i

/-- The canonical extension witnesses satisfaction exactly when the source model does. -/
theorem holds_iff_eval_extend (h : Realizes (skeleton Γ test).atoms M τ) :
    Γ.Holds M ↔ (skeleton Γ test).cnf.eval ((skeleton Γ test).extend τ) = true :=
  Proofs.holds_iff_eval_extend h

/-- A satisfying assignment projects to satisfaction in any model realizing its theory atoms. -/
theorem holds_of_cnf (hr : Realizes (skeleton Γ test).atoms M τ)
    (h : (skeleton Γ test).cnf.eval τ = true) : Γ.Holds M :=
  Proofs.holds_of_cnf hr h

/-- Model-by-model equisatisfiability, with the fresh variables existentially quantified. -/
theorem holds_iff_exists_assignment (Γ : Uflia.Problem A) (test : Option (AtomTest A)) (M : Uflia.Model A) :
    Γ.Holds M ↔ ∃ τ, Realizes (skeleton Γ test).atoms M τ ∧ (skeleton Γ test).cnf.eval τ = true :=
  Proofs.holds_iff_exists_assignment Γ test M

theorem sat_iff (Γ : Uflia.Problem A) (test : Option (AtomTest A)) :
    Γ.Sat ↔ ∃ τ, (skeleton Γ test).cnf.eval τ = true ∧ Realizable (skeleton Γ test).atoms τ :=
  Proofs.sat_iff Γ test

/-- The theory assumptions in a Boolean trail hold in any model realizing its assignment. -/
theorem Skeleton.projectTrail_holds (s : Skeleton A) (hr : Realizes s.atoms M τ)
    (trail : List SAT.Lit) (h : ∀ l ∈ trail, l.eval τ = true) : (s.projectTrail trail).Holds M :=
  Proofs.projectTrail_holds s hr trail h

/-- Append theory-valid clauses in the existing AtomMap numbering before refuting the CNF. -/
theorem unsat_of_learned_unsat {G : Problem (skeleton Γ test).atoms}
    (hG : ∀ C ∈ G, ValidClause (skeleton Γ test).atoms C)
    (h : SAT.CNF.Unsat ((skeleton Γ test).cnf ++ abstract (skeleton Γ test).atoms G)) :
    Γ.Unsat :=
  Proofs.unsat_of_learned_unsat hG h

/-- Pure propositional refutation gives a sound reduction to the existing SAT backend. -/
def unsatReduction (test : Option (AtomTest A) := none) :
    SoundReduction (Uflia.Problem.Unsat (A := A)) SAT.CNF.Unsat :=
  .ofFunction (fun Γ => (skeleton Γ test).cnf) fun Γ h =>
    unsat_of_learned_unsat (Γ := Γ) (test := test) (G := []) (by simp) (by simpa [abstract] using h)

theorem Skeleton.cnf_no_zero (s : Skeleton A) : ∀ C ∈ s.cnf, (0 : SAT.Lit) ∉ C :=
  Proofs.cnf_no_zero s

theorem Skeleton.dimacs_roundtrip (s : Skeleton A) :
    SAT.Dimacs.cnf (SAT.Dimacs.write s.cnf) = s.cnf :=
  Proofs.dimacs_roundtrip s

end Silmaril.Logic.Smt.DPLLT.Clausification
