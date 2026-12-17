module

public import Silmaril.SSA.KrishnaswamiLift.Generic.Defs
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaEff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEff.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable (𝓔 : CEffAlg T) {Γ Δ : Ctx S}

theorem CEffAlg.wk_one {A : S.Ty} : 𝓔.wk (A := A) (𝓔.one (Γ := Γ)) = 𝓔.one := by
  rw [𝓔.wk_eq, 𝓔.subst_one]

/-- (F5): the meaning of `ε ∨ ε'` is the conjunction of the meanings. -/
theorem CEffAlg.fx_join_eq (ε ε' : 𝓔.E Γ) : 𝓔.fx (𝓔.join ε ε') = (𝓔.fx ε).both (𝓔.fx ε') := by
  show Fx.mk _ _ _ = Fx.mk _ _ _
  congr 1 <;> exact propext ⟨𝓔.pred_join _ _ _, fun h => 𝓔.pred_join_mk _ _ _ h.1 h.2⟩

variable {𝓔}

theorem CEffAlg.le_of_eq (P : CAssn T Γ) {ε ε' : 𝓔.E Γ} (h : ε = ε') : 𝓔.le P ε ε' := h ▸ 𝓔.le_refl P ε

variable (𝓔)

/-- `⟨detach(a)⟩ · ε ≤ ⟨detach(−)⟩ · ε`, for the newest variable `a` and `ε` over the rest. -/
theorem CEffAlg.detach_wk_le (P : CAssn T (.base T.tid :: Γ)) (ε : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq (𝓔.detach (.var .z)) (𝓔.wk ε)) (𝓔.wk (𝓔.seq 𝓔.detachAny ε)) := by
  rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_detachAny, ← 𝓔.wk_eq]
  exact Vff77e904.Ref.CEffAlg.seq_mono_left (𝓔.detach_le_any P _) _

/-- `ε₂ · (⟨join(a)⟩ · ε) ≤ ε₂ · (⟨join(−)⟩ · ε)`, for the newest variable `a`. -/
theorem CEffAlg.joinT_wk_le (P : CAssn T (.base T.tid :: Γ)) (ε₂ ε : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq (𝓔.wk ε₂) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))
      (𝓔.wk (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))) := by
  rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_seq, 𝓔.subst_joinAny, ← 𝓔.wk_eq, ← 𝓔.wk_eq]
  exact Vff77e904.Ref.CEffAlg.seq_mono_right _ (Vff77e904.Ref.CEffAlg.seq_mono_left (𝓔.joinT_le_any P _) _)

end SSA.V2cf150ea.Ref

namespace SSA.Vff77e904.Ref.CEffAlg
export SSA.V2cf150ea.Ref.CEffAlg (detach_wk_le fx_join_eq joinT_wk_le le_of_eq wk_one)
end SSA.Vff77e904.Ref.CEffAlg
