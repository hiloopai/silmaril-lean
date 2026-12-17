module

import Silmaril.SSA.Refinement.Uniform.HistoryRuns.Thms

/-! Audit the width of Neel Krishnaswami's unrestricted uniformity hypotheses. -/

namespace SSA.Refinement.Uniform
open Nom SepAlg Pool HistoryRuns
open scoped ProdAlg PoolTraces.Uniformity
noncomputable section

-- A universal law even just at integer atoms, for progressing models with
-- precise thread assertions, would give it at this concrete model.
example :
    ¬ (∀ {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {W : Type} [NomSepAlg ℤ W]
        (I : Designated.Ref.Model ℤ B W) (T : Designated.Ref.ThrModel I.toInterpretation N)
        (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 ℤ W)
        (hl : ∀ a, I.mach.LocalAct a), (∀ a w, I.Mt.step a w ≠ some ∅) → (∀ φ, Precise T.sem φ) →
          (SC.EqSemRuns.pool T he hi hw hl).Unif) :=
  fun allModels => not_unif (allModels model thr equivariant noInvent w1 localAct progress precise)

example : (PoolOrders.SC.EqSem.pool thr equivariant noInvent w1 localAct).UnifN ∧
    ¬ (PoolOrders.SC.EqSem.pool thr equivariant noInvent w1 localAct).Unif :=
  ⟨PoolOrders.SC.EqSem.pool_unifN thr equivariant noInvent w1 localAct, not_unif_stageOne⟩

example : (SC.EqSemRuns.pool thr equivariant noInvent w1 localAct).UnifN ∧
    ¬ (SC.EqSemRuns.pool thr equivariant noInvent w1 localAct).Unif :=
  ⟨SC.EqSemRuns.pool_unifN thr equivariant noInvent w1 localAct, not_unif⟩

example : ¬ onRuns.UnifOn (fun _ _ τ => (Set.range τ).Finite) :=
  not_unifOn (Set.Subsingleton.finite (fun _ _ _ _ => rfl))

example : Infs machine sem observer {0} (start (Labels.feedbackL.den () 0)) 0 ∧
    ¬ Infs machine sem observer {0} (start (Labels.feedbackR.den () 0)) 0 := by
  erw [Labels.feedbackLDen, Labels.feedbackRDen]
  exact ⟨linkedInfs, rankedNoInfs⟩

-- Two linked keys are 1 and 2. Only the pointer in the second ticket
-- is changed, to 3. The reader tests both tickets at its next mark.
example :
    (∃ w, Join (ticket 2 (1, .inr 3)) (linkFrame 1 0 false) w) ∧
    (∃ w, Join (ticket 2 (1, .inr 1)) (linkFrame 1 0 true) w) ∧
    ¬ (∃ w, Join (ticket 2 (1, .inr 3)) (linkFrame 1 0 true) w) := by
  have ne : (2 : ℤ) ≠ 1 := by decide
  rw [link_fits ne, link_fits ne, link_fits ne]
  simp

-- Distinct outcomes survive nominal identification of fresh allocations.
example (i : ℕ) : ∃ O, machine.step (alloc (.inl ())) (writer i) = some O ∧ O.Infinite := by
  refine ⟨outcomes (.inl ()) (writer i), ?_, infinite_choices i⟩
  exact Machine.only_step_of (M := baseMachine.withGhost (Ref.TyDen model.base))
    (𝒜 := Machine.TStepD16 ℤ plain (Ref.TyDen model.base) World) (a := alloc (.inl ())) trivial (writer i)

end
end SSA.Refinement.Uniform
