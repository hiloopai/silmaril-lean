module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Designated.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_n1_not_showsStuckS_part (γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) :
    ∃ q ∈ (n1Pre (𝔸 := 𝔸)).sat γ, ∀ D : Finset 𝔸,
      ¬ Pool.ShowsStuckS (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) q.1 := by
  refine ⟨(cellAt (1 / 2) half_pos' half_le_one false (.var .z) lockR.wk γ,
    Obs.obs ((1 : ℕ) : WithTop ℕ) ∅), ?_, fun D => ?_⟩
  · unfold n1Pre
    rw [halfF_assn]
    exact ⟨(emp, Obs.obs ((1 : ℕ) : WithTop ℕ) ∅),
      (cellAt (1 / 2) half_pos' half_le_one false (.var .z) lockR.wk γ, Obs.none), ⟨rfl, rfl⟩,
      ⟨rfl, rfl, thr_precise _⟩,
      prod_join_iff.2 ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩
  · obtain ⟨x, hx⟩ : ∃ x, (n1R (𝔸 := 𝔸)).den γ = Tree.ret x :=
      ⟨PUnit.unit, by simp only [n1R, CTm.den, Interpretation.val_lg, Interpretation.val]⟩
    have e : (n1L (𝔸 := 𝔸)).den γ =
        Pool.acquireN ((thr 𝔸).lckN.nm ((model 𝔸).val (Tm.var .z) γ))
          (Pool.releaseN ((thr 𝔸).lckN.nm ((model 𝔸).val (Tm.var .z) γ)) (n1R.den γ)) := by
      unfold n1L
      rw [CTm.den_acquire, CTm.den_release]
      rfl
    rw [e, hx]
    exact Pool.not_showsStuckS_acquire_release (thr_precise _) _ x D

theorem proof_n1_not_leR : ¬ CEqReg (poolEqR 𝔸) n1Ty (CTm.choice n1L n1R) n1R n1Pre := fun h => by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  let γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc] := ((PUnit.unit, ℓ), ℓ)
  obtain ⟨q, hq, hn⟩ := proof_n1_not_showsStuckS_part γ
  exact hn (supp γ ∪ supp q.1)
    ((ceqReg_poolEqR_le_iff.1 h).2.2 γ q hq _ Finset.subset_union_left
      Finset.subset_union_right).2

end

end SC.Std

end SSA.Designated
