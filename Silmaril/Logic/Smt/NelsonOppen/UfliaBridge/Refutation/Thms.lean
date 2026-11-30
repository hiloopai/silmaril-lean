module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Thms
public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge.Refutation

@[expose] public section

/-! # Checked refutations of typed UFLIA problems

The mixed checker purifies the translated problem and checks local refutation evidence
for every arrangement. Acceptance proves unsatisfiability in the standard typed UFLIA
semantics. A missing or rejected local certificate yields no semantic conclusion.
-/

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

open Silmaril.Logic.Institution.Examples

variable {U : Type} {A : Uflia.Signature U}

/-- The generated literal list holds in each glued standard model exactly when the source
problem holds in that model. -/
theorem holds_mixedInput_iff (M : Uflia.Model A) (Γ : Uflia.Problem A) :
    LiteralsHold (toFOLModel M) (mixedInput Γ) (fun i => i.elim0) ↔ Γ.Holds M :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.holds_mixedInput_iff M Γ

/-- Refuting the generated mixed sentences with standard-valid right axioms refutes the
typed problem. The UF side has no background axioms. -/
theorem unsat_of_mixedSentences_unsat {T : Set (FOL.Sentence (builtinLanguage U).toFOL)}
    (valid : ValidBuiltinTheory T) {Γ : Uflia.Problem A}
    (h : (FOL.room (language A).toFOL).Unsatisfiable (mixedSentences ∅ T (mixedInput Γ))) :
    Γ.Unsat :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.unsat_of_mixedSentences_unsat valid h

/-- Check local evidence for a typed problem using the mixed purification and arrangement
checker. The right background theory may be empty or carry a standard-validity proof. -/
def refutationChecker [DecidableEq U]
    {T : Set (FOL.Sentence (builtinLanguage U).toFOL)} (valid : ValidBuiltinTheory T)
    {EL : {n : Nat} → (Δ : Fin n → Uflia.SortCode U) →
      List (FOL.Formula (ufLanguage A).toFOL Δ) → Type}
    {ER : {n : Nat} → (Δ : Fin n → Uflia.SortCode U) →
      List (FOL.Formula (builtinLanguage U).toFOL Δ) → Type}
    (left : ∀ {n : Nat} (Δ : Fin n → Uflia.SortCode U),
      SoundChecker (fun Φ => ¬ SideSat ∅ Δ Φ) (EL Δ))
    (right : ∀ {n : Nat} (Δ : Fin n → Uflia.SortCode U),
      SoundChecker (fun Ψ => ¬ SideSat T Δ Ψ) (ER Δ)) :
    SoundChecker Uflia.Problem.Unsat (Evidence EL ER) where
  check Γ e := (mixedRefutationChecker left right).check (mixedInput Γ) e
  sound {p e} h := unsat_of_mixedSentences_unsat valid
    ((mixedRefutationChecker left right).sound (p := mixedInput p) (e := e) h)

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge
