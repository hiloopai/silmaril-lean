module

public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Defs
import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Thms
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Thms

public section

namespace Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Smt.NelsonOppen Silmaril.Logic.Smt.NelsonOppen.UfliaBridge
open Silmaril.Logic.Smt

variable {U : Type} {A : Uflia.Signature U}

theorem holds_mixedInput_iff (M : Uflia.Model A) (Γ : Uflia.Problem A) :
    LiteralsHold (toFOLModel M) (mixedInput Γ) (fun i => i.elim0) ↔ Γ.Holds M := by
  change (∀ f ∈ (mixedInput Γ).map Literal.toFormula, f.Holds (toFOLModel M) _) ↔ _
  simp only [mixedInput, List.map_map, List.forall_mem_map]
  exact forall₂_congr fun φ _ => Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.holds_translateAssertion M φ

theorem unsat_of_mixedSentences_unsat {T : Set (FOL.Sentence (builtinLanguage U).toFOL)}
    (valid : ValidBuiltinTheory T) {Γ : Uflia.Problem A}
    (h : (FOL.room (language A).toFOL).Unsatisfiable (mixedSentences ∅ T (mixedInput Γ))) :
    Γ.Unsat := by
  rintro ⟨M, hM⟩
  apply h
  apply (satisfiable_mixedSentences_iff (mixedInput Γ)).2
  refine ⟨toFOLModel M, fun i => i.elim0, ?_, (holds_mixedInput_iff M Γ).2 hM⟩
  rintro _ (⟨_, ⟨⟩, _⟩ | ⟨φ, hφ, rfl⟩)
  exact (FOL.Sentence.holds_map ((ufLanguage A).inr (builtinLanguage U)) (toFOLModel M) φ).2
    (valid M.carriers φ hφ)

end Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge
