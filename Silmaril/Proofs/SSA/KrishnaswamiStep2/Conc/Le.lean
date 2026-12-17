module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.Le.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem CEffAlg.proof_wk_join (𝓔 : CEffAlg T) {A : S.Ty} (ε ε' : 𝓔.E Γ) :
    𝓔.wk (A := A) (𝓔.join ε ε') = 𝓔.join (𝓔.wk ε) (𝓔.wk ε') := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_join]

namespace CDerOn

variable (H : ChoiceRules 𝒪 𝓔 Ax R b)

include H

theorem proof_choice {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (.reg .part L (CTm.choice r r') P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) (𝓔.join ε ε'))) := by
  obtain ⟨a, e, hside, hex, hpre, hpost⟩ := H.spec ξ P
  refine .conseq H.conseq .part (.op H.op .part a I.flip.unit e (F := P) hside hex ?_) hpre
  rw [𝓔.proof_wk_join]
  refine .case H.case .part ?_ ?_
  · exact .conseq H.conseq .part
      (((h.wk_reg H.conseq H.fresh H.lawSubst _).wk_reg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)
  · exact .conseq H.conseq .part
      (((h'.wk_reg H.conseq H.fresh H.lawSubst _).wk_reg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)

end CDerOn

end Ref

end SSA.Vff77e904
