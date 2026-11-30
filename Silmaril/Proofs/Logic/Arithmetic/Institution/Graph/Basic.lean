module

public import Silmaril.Logic.Arithmetic.Institution.Graph.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.Arithmetic.Institution

open Silmaril.Inst
open Silmaril.Logic.Arithmetic Silmaril.Logic.Arithmetic.Institution
open Silmaril.Logic.Institution (DevGraph)
open Silmaril.Logic.Institution.Examples

theorem additive_entails_iff (Γ : Set (UFOL.Sentence Buchi.presburgerSignature))
    (φ : UFOL.Sentence Buchi.presburgerSignature) :
    Buchi.presburger.Entails (S := signature) Γ φ ↔ fullStandardRoom.Entails
      ((compileSentence ∘ presburgerFormula) '' Γ) (compileSentence (presburgerFormula φ)) := by
  have expansive : graphSpec.AllModelExpansive := by
    intro e he
    simp only [graphSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact presburgerToNat_modelExpansive
    · exact natToFullStandard_modelExpansive
  exact graphSpec.entails_path_iff expansive additivePath signature Γ φ

theorem fullStandard_mem_development_iff (Γ : Context 0) :
    fullStandardModel ∈ (development Γ).models .secondOrder ↔ Satisfies Fin.elim0 Γ := by
  refine ((development Γ).mem_models_iff .secondOrder fullStandardModel).trans ?_
  constructor
  · intro h
    exact ((development Γ).mem_models_iff .arithmetic natModel).mp
      (h.2.1 .arithmetic compileLink rfl) |>.1
  · intro h
    refine ⟨fun _ hφ => False.elim hφ, ?_, fun _ _ hσ => False.elim hσ,
      fun _ _ hσ => False.elim hσ⟩
    intro K σ hσ
    cases K with
    | arithmetic =>
      have eq : σ = compileLink := hσ
      subst σ
      apply ((development Γ).mem_models_iff .arithmetic natModel).mpr
      refine ⟨h, ?_, fun _ _ hσ => False.elim hσ, fun _ _ hσ => False.elim hσ⟩
      intro K σ hσ
      cases K <;> exact False.elim hσ
    | secondOrder => exact False.elim hσ

theorem development_derivation {Γ : Context 0} {φ : Sentence} (d : PAProof Γ φ) :
    (development Γ).LocalImpl .secondOrder {compileSentence φ} := by
  intro M hM ψ hψ
  have eqModel : M = fullStandardModel := Subsingleton.elim (α := Unit) M ()
  subst M
  have hΓ := (fullStandard_mem_development_iff Γ).mp hM
  have eq : ψ = compileSentence φ := hψ
  subst ψ
  exact (Silmaril.Logic.Arithmetic.Institution.compile_sat φ).mpr (paSound d Fin.elim0 hΓ)

end Silmaril.Proofs.Logic.Arithmetic.Institution
