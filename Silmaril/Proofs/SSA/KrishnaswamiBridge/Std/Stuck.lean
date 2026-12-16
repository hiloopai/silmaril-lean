module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.UnitPred.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_n1_not_showsStuckS (γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc])
    (D : Finset 𝔸) :
    ∃ q ∈ (n1Pre (𝔸 := 𝔸)).sat γ,
      ¬ Pool.ShowsStuckS (modelD16 𝔸).Mt (thrD16 𝔸).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) q.1 := by
  refine ⟨(cellAtD16 (1 / 2) half_pos' half_le_one false (.var .z) lockRD16.wk γ,
    Obs.obs ((1 : ℕ) : WithTop ℕ) ∅), ?_, ?_⟩
  · unfold n1Pre
    rw [halfF_assnD16]
    exact ⟨(emp, Obs.obs ((1 : ℕ) : WithTop ℕ) ∅),
      (cellAtD16 (1 / 2) half_pos' half_le_one false (.var .z) lockRD16.wk γ, Obs.none), ⟨rfl, rfl⟩,
      ⟨rfl, rfl, thr_preciseD16 _⟩,
      prod_join_iff.2 ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩
  · obtain ⟨x, hx⟩ : ∃ x, (n1R (𝔸 := 𝔸)).den γ = Tree.ret x :=
      ⟨PUnit.unit, by simp only [n1R, CTm9BA.den, ModelD16.val_lg, ModelD16.val]⟩
    have e : (n1L (𝔸 := 𝔸)).den γ =
        Pool.acquireN ((thrD16 𝔸).lckN.nm ((modelD16 𝔸).val (Tm.var .z) γ))
          (Pool.releaseN ((thrD16 𝔸).lckN.nm ((modelD16 𝔸).val (Tm.var .z) γ)) (n1R.den γ)) := by
      unfold n1L
      rw [CTm9BA.den_acquire, CTm9BA.den_release]
      rfl
    rw [e, hx]
    exact Pool.not_showsStuckS_acquire_release (thr_preciseD16 _) _ x D

end

end Std

end SSA
