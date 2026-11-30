module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Defs
public import Silmaril.Logic.Smt.DPLLT.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Calculus.Soundness
import Silmaril.Proofs.Logic.Smt.DPLLT.Calculus.Completeness

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {σ core : Trail atoms} {F : Problem atoms} {C : Clause atoms}
variable {l : Literal atoms} {M : Uflia.Model A} {τ : Assignment}
variable {oracle : TheoryOracle atoms} {result : Outcome A}

/-- The two decision branches cover every model of the current trail. -/
theorem holds_decision (h : σ.Holds M) :
    Trail.Holds (l :: σ) M ∨ Trail.Holds (opposite l :: σ) M :=
  Proofs.holds_decision h

theorem falsifies_sound (h : Falsifies σ C) (hσ : σ.Agrees τ) :
    (abstractClause atoms C).eval τ = false :=
  Proofs.falsifies_sound h hσ

theorem falsifies_of_total (total : Total σ) (agrees : σ.Agrees τ)
    (hC : (abstractClause atoms C).eval τ = false) : Falsifies σ C :=
  Proofs.falsifies_of_total total agrees hC

theorem unit_sound (h : IsUnit σ C l) (hσ : σ.Agrees τ)
    (hC : (abstractClause atoms C).eval τ = true) : Trail.Agrees (l :: σ) τ :=
  Proofs.unit_sound h hσ hC

/-- Interpret the existing institution certificate against the signed trail. -/
theorem holds_trailTheory :
    M ∈ (Uflia.room A).modelsOf (trailTheory σ) ↔ σ.Holds M :=
  Proofs.holds_trailTheory

theorem TheoryOracle.refutes_sound (h : oracle.Refutes σ) (M : Uflia.Model A) :
    ¬ σ.Holds M :=
  Proofs.refutes_sound h M

theorem theoryConflict_sound (support : core ⊆ σ) (h : oracle.Refutes core) :
    ¬ σ.Holds M :=
  Proofs.theoryConflict_sound support h

theorem theoryPropagate_sound (support : core ⊆ σ) (h : oracle.Refutes (opposite l :: core))
    (hσ : σ.Holds M) : Trail.Holds (l :: σ) M :=
  Proofs.theoryPropagate_sound support h hσ

/-- Refuting the assumptions licenses their blocking clause anywhere in the tree. -/
theorem TheoryOracle.valid_blockingClause (h : oracle.Refutes core) :
    ValidClause atoms core.blockingClause :=
  (valid_blockingClause_iff core).2 (TheoryOracle.refutes_sound h)

theorem holds_learn_iff (h : ValidClause atoms C) :
    (recompose atoms (C :: F)).Holds M ↔ (recompose atoms F).Holds M :=
  Proofs.holds_learn_iff h

/-- Every checked derivation has the claimed semantics at its starting node. -/
theorem Derivation.sound (h : Derivation oracle F σ result) : result.Holds F σ :=
  Proofs.sound h

theorem Derivation.unsat (h : Derivation oracle F [] .unsat) : (recompose atoms F).Unsat :=
  fun ⟨M, hM⟩ => h.sound M (by simp [Trail.Holds]) hM

theorem Derivation.sat_model (h : Derivation oracle F σ (.sat M)) :
    (recompose atoms F).Holds M :=
  h.sound.2

theorem CheckedResult.sound (answer : CheckedResult oracle F σ) :
    answer.val.Holds F σ :=
  answer.property.sound

/-- With an oracle answer for every total trail, finite splitting yields
a checked outcome for every finite CNF and starting trail. -/
theorem complete (h : oracle.Complete) (F : Problem atoms) (σ : Trail atoms) :
    ∃ result, Derivation oracle F σ result :=
  Proofs.complete h F σ

theorem unsat_iff (h : oracle.Complete) (F : Problem atoms) :
    Derivation oracle F [] .unsat ↔ (recompose atoms F).Unsat :=
  Proofs.unsat_iff h F

end Silmaril.Logic.Smt.DPLLT.Calculus
