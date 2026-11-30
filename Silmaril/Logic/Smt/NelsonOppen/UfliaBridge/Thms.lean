module

public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge.Bridge

@[expose] public section

/-! # Semantics of the typed UFLIA bridge

An abstract UFLIA problem translates to a finite conjunction of equalities at the Boolean
sort. For purification, each `translateAssertion` supplies a sign and two ground terms for
an equality atom over `(ufLanguage A).sum (builtinLanguage U)`. The initial assignment has
empty context. For composition, the two languages use the ordinary fixed-sort FOL inclusions.

Refutations in all FOL structures for the sum signature transfer to UFLIA. The satisfiability
equivalence ranges over structures whose built-in reduct has the exact interpretation prescribed
by `IsStandard`. The unrestricted FOL query for `[false]` has a one-element model, while the
standard model class refutes it. The built-in theory used in a FOL refutation may contain any
sentences valid under `builtinStructure`.
-/

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

open Silmaril.Logic.Institution.Examples

variable {U : Type} {A : Uflia.Signature U}

/-- The left and right tags interpret the original UFLIA operation. -/
theorem apply_translateOperation (M : Uflia.Model A)
    {n : Nat} {inputs : Fin n → Uflia.SortCode U} {output : Uflia.SortCode U}
    (o : Uflia.Operation A n inputs output)
    (args : ∀ i, M.carriers.value (inputs i)) :
    (toFOLModel M).op (translateOperation o) args = M.apply o args :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.apply_translateOperation M o args

/-- Translation preserves the value of every ground term. -/
theorem eval_translateTerm (M : Uflia.Model A) {s : Uflia.SortCode U} (t : Uflia.Term A s) :
    (translateTerm t).eval (toFOLModel M).toAlgebra (fun i => i.elim0) = M.eval t :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.eval_translateTerm M t

/-- An assertion holds iff the translated equality with the built-in `true` holds. -/
theorem holds_translateAssertion (M : Uflia.Model A) (φ : Uflia.Formula A) :
    (translateAssertion φ).toSentence.Holds (toFOLModel M) ↔ M.Holds φ :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.holds_translateAssertion M φ

/-- The translated query holds in the glued structure iff the input problem holds. -/
theorem models_query_iff (M : Uflia.Model A) (Γ : Uflia.Problem A) :
    toFOLModel M ∈ (FOL.room (language A).toFOL).modelsOf (query Γ) ↔ Γ.Holds M :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.models_query_iff M Γ

/-- Every source model expands to a structure in the standard class. -/
theorem toFOLModel_isStandard (M : Uflia.Model A) : IsStandard (toFOLModel M) :=
  ⟨M.carriers, rfl⟩

/-- Reconstruct a UFLIA model using the standard carriers and the arbitrary left operations. -/
theorem exists_model_of_isStandard {N : FOL.Structure (language A).toFOL}
    (h : IsStandard N) : ∃ M : Uflia.Model A, toFOLModel M = N :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.exists_model_of_isStandard h

/-- Exact satisfiability correspondence on the standard class. -/
theorem sat_iff_exists_standard_model (Γ : Uflia.Problem A) :
    Γ.Sat ↔ ∃ N : FOL.Structure (language A).toFOL,
      IsStandard N ∧ N ∈ (FOL.room (language A).toFOL).modelsOf (query Γ) :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.sat_iff_exists_standard_model Γ

/-- Refuting the translated query in all FOL structures refutes the original problem. -/
theorem unsat_of_query_unsat {Γ : Uflia.Problem A}
    (h : ¬ ∃ N, N ∈ (FOL.room (language A).toFOL).modelsOf (query Γ)) : Γ.Unsat := by
  rintro ⟨M, hM⟩
  exact h ⟨toFOLModel M, (models_query_iff M Γ).2 hM⟩

/-- A refutation may also use any right-side theory validated in every standard
built-in structure. -/
theorem unsat_of_query_with_builtin_theory_unsat {Γ : Uflia.Problem A}
    (T : Set (FOL.Sentence (builtinLanguage U).toFOL))
    (valid : ∀ C : Uflia.Carriers U, builtinStructure C ∈ (FOL.room (builtinLanguage U).toFOL).modelsOf T)
    (h : ¬ ∃ N, N ∈ (FOL.room (language A).toFOL).modelsOf
      (query Γ ∪ FOL.Sentence.map ((ufLanguage A).inr (builtinLanguage U)) '' T)) : Γ.Unsat :=
  Proofs.Logic.Smt.NelsonOppen.UfliaBridge.unsat_of_query_with_builtin_theory_unsat T valid h

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge
