module

public import Silmaril.SSA.KrishnaswamiBridge.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitPred.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_n1_not_showsStuckS (γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc])
    (D : Finset 𝔸) :
    ∃ q ∈ (n1Pre (𝔸 := 𝔸)).sat γ,
      ¬ Pool.ShowsStuckS (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) q.1 := by
  refine ⟨(cellAt (1 / 2) half_pos' half_le_one false (.var .z) lockR.wk γ,
    Obs.obs ((1 : ℕ) : WithTop ℕ) ∅), ?_, ?_⟩
  · unfold n1Pre
    rw [halfF_assn]
    exact ⟨(emp, Obs.obs ((1 : ℕ) : WithTop ℕ) ∅),
      (cellAt (1 / 2) half_pos' half_le_one false (.var .z) lockR.wk γ, Obs.none), ⟨rfl, rfl⟩,
      ⟨rfl, rfl, thr_precise _⟩,
      prod_join_iff.2 ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩
  · obtain ⟨x, hx⟩ : ∃ x, (n1R (𝔸 := 𝔸)).den γ = Tree.ret x :=
      ⟨PUnit.unit, by simp only [n1R, Ref.CTm.den, Interpretation.val_lg, Interpretation.val]⟩
    have e : (n1L (𝔸 := 𝔸)).den γ =
        Pool.acquireN ((thr 𝔸).lckN.nm ((model 𝔸).val (Tm.var .z) γ))
          (Pool.releaseN ((thr 𝔸).lckN.nm ((model 𝔸).val (Tm.var .z) γ)) (n1R.den γ)) := by
      unfold n1L
      rw [Ref.CTm.den_acquire, Ref.CTm.den_release]
      rfl
    rw [e, hx]
    exact Pool.not_showsStuckS_acquire_release (thr_precise _) _ x D

end

end SC.Std

end SSA.Designated
