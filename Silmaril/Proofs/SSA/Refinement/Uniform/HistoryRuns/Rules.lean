module

public import Silmaril.SSA.Refinement.Uniform.HistoryRuns.Defs

/-! Apply Krishnaswami's two label rules to the existing closed history programs. -/

public section

namespace SSA.Refinement.Uniform.HistoryRuns.Proofs
open Nom Pool Designated.SC Designated.Ref
open scoped ProdAlg PoolTraces.Uniformity

open Labels (roundL roundR feedbackL feedbackR M K)

theorem square_safe : CEqLab stageOne (.prod K K) roundL roundR M := by
  intro γ x q hq D hd hp
  have s := Labels.roundEq γ x q hq D hd hp
  exact ⟨s.1, s.2.1, Labels.roundRuns γ x q D hq hd hp⟩

theorem square_runs : SC.CEqLabRuns onRuns (.prod K K) roundL roundR M := by
  intro γ x q hq D hd hp
  exact _root_.SSA.SC.PoolRel.poolRelRuns (fun _ _ sub _ h => ⟨h.1, h.2.trans sub⟩)
    (fun _ _ _ => subset_rfl) (square_safe γ x q hq D hd hp)

private theorem support_unit : supp (𝔸 := ℤ) () = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

private theorem known : supp (𝔸 := ℤ) () ∪ supp (0 : ℤ) ⊆ {0} := by simp [supp_name, support_unit]

theorem not_feedback_safe : ¬ CEqLab stageOne K feedbackL feedbackR M :=
  fun h => Labels.feedbackNotLeRet (h () (0 : ℤ) (initial, Obs.none) ⟨0, rfl⟩ {0} known initialEntry.2).2.2.1

theorem not_feedback_runs : ¬ SC.CEqLabRuns onRuns K feedbackL feedbackR M :=
  fun h => Labels.feedbackNotLeRet (h () (0 : ℤ) (initial, Obs.none) ⟨0, rfl⟩ {0} known initialEntry.2).2.2.1

private theorem valid {l k : language.LTy} {L : LTyR thr.parts [] l} {J : LTyR thr.parts [] k}
    {a : CTm thr [] (Comp.all9BA []) l (.lab k)} (h : CValidLab L a J) : (scRuns thr).ValidLab L a J :=
  fun γ x => scPart_validAt_runs (h γ x)

variable {P : ∀ {X Z : Type} [Nominal ℤ X] [Nominal ℤ Z], Finset ℤ → Set (X × Share) → (X → Z) → Prop}

private theorem guard (allow : P ∅ (entries ℤ) erase) (γ : model.env []) (o : Obs)
    (τ : model.lab Labels.key → model.lab Labels.unit) : P (supp γ) (postD M γ o) τ := by
  have env : supp (𝔸 := ℤ) γ = ∅ := support_unit
  have mem : postD M γ o = entries ℤ := by
    ext ⟨x, p⟩
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨∅, h⟩⟩
  have eq : τ = erase := rfl
  rw [env, mem, eq]
  exact allow

theorem not_unifOn_stageOne (allow : P ∅ (entries ℤ) erase) : ¬ stageOne.UnifOn P :=
  fun h => not_feedback_safe (CEqLab.fixUnifOn equivariant w1 h Labels.pureErase
    (fun γ o τ _ => guard allow γ o τ)
    Labels.validExit Labels.validSource Labels.validTarget Labels.validErase square_safe)

theorem not_unifOn (allow : P ∅ (entries ℤ) erase) : ¬ onRuns.UnifOn P :=
  fun h => not_feedback_runs (SC.CEqLabRuns.fixUnifOn w1 h Labels.pureErase
    (fun γ o τ _ => guard allow γ o τ)
    (valid Labels.validExit) (valid Labels.validSource) (valid Labels.validTarget) (valid Labels.validErase) square_runs)

theorem not_unif_one_name :
    ¬ onRuns.UnifOn (fun sc J τ => (Set.range τ).Subsingleton ∧
      ∀ x p, (x, p) ∈ J → (supp x \ (sc ∪ supp (τ x) ∪ supp p)).card ≤ 1) := by
  apply not_unifOn
  refine ⟨fun _ _ _ _ => rfl, fun x p _ => ?_⟩
  rw [supp_name]
  exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_singleton x)

end SSA.Refinement.Uniform.HistoryRuns.Proofs
