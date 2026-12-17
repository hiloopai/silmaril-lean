module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Le.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Le.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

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

namespace CDerOn

variable (H : Vff77e904.Ref.ChoiceRules 𝒪 𝓔 Ax R b)

include H

theorem proof_choice {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (.reg .part L (CTm.choice r r') P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) (𝓔.join ε ε'))) := by
  obtain ⟨a, e, hside, hex, hpre, hpost⟩ := H.spec ξ P
  refine .conseq H.conseq .part (.op H.op .part a I.flip.unit e (F := P) hside hex ?_) hpre
  rw [𝓔.wk_join]
  refine .case H.case .part ?_ ?_
  · exact .conseq H.conseq .part
      (((h.wk_reg H.conseq H.fresh H.lawSubst _).wk_reg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)
  · exact .conseq H.conseq .part
      (((h'.wk_reg H.conseq H.fresh H.lawSubst _).wk_reg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)

theorem proof_congChoice {P : CAssn T Γ} {r₁ r₁' r₂ r₂' : CTm T Γ ξ l .reg}
    (h₁ : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r₁ r₁' P)) (h₂ : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r₂ r₂' P)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r₁ r₂) (CTm.choice r₁' r₂') P) := by
  obtain ⟨a, e, hside, hex, hpre, hpost⟩ := H.spec ξ P
  refine .eqConseq H.eqConseq (.congOp H.congOp a I.flip.unit e (F := P) hside hex ?_) hpre
  refine .congCase H.congCase ?_ ?_
  · exact .eqConseq H.eqConseq
      (((h₁.wk_eqReg H.conseq H.fresh H.lawSubst _).wk_eqReg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)
  · exact .eqConseq H.eqConseq
      (((h₂.wk_eqReg H.conseq H.fresh H.lawSubst _).wk_eqReg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)

theorem proof_choice_idem {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r r) r P) := by
  obtain ⟨a, e, hside, hex, hpre, hpost⟩ := H.spec ξ P
  have hw := h.wk_reg H.conseq H.fresh H.lawSubst (S.etrg I.flip.op)
  have hww := hw.wk_reg H.conseq H.fresh H.lawSubst (Ty.unit : S.Ty)
  have hcase : CDerOn 𝒪 𝓔 Ax R (.reg .part L.wk (.case I.flip.scrut r.wk.wk r.wk.wk)
      ((OpSpec.postAt a (I.flip.unit (Γ := ξ.ctx)).lg e).star P.wk)
      (𝓔.join (𝓔.wk ε) (𝓔.wk ε))) :=
    .case H.case .part (.conseq H.conseq .part hww (entails_branch hpost))
      (.conseq H.conseq .part hww (entails_branch hpost))
  have hone : CDerOn 𝒪 𝓔 Ax R (.reg .part L.wk r.wk
      ((OpSpec.postAt a (I.flip.unit (Γ := ξ.ctx)).lg e).star P.wk)
      (𝓔.wk ε)) := .conseq H.conseq .part hw hpost
  have heta : CDerOn 𝒪 𝓔 Ax R (.eqReg b L.wk (.case I.flip.scrut r.wk.wk r.wk.wk) r.wk
      ((OpSpec.postAt a (I.flip.unit (Γ := ξ.ctx)).lg e).star P.wk)) := by
    have key := CDerOn.sumEta H.sumEta (v := I.flip.scrut)
      (r := (r.wk (A := S.etrg I.flip.op)).wk (A := Ty.sum .unit .unit))
      (by rw [CTm.wk_substTop, CTm.wk_substTop]; exact hcase)
      (by rw [CTm.wk_subst₁]; exact hone)
    rwa [CTm.wk_substTop, CTm.wk_substTop, CTm.wk_subst₁] at key
  have hop : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.op I.flip.op I.flip.unit r.wk) P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) ε)) :=
    .conseq H.conseq .part (.op H.op .part a I.flip.unit e (F := P) hside hex hone) hpre
  exact .transReg H.trans
    (.eqConseq H.eqConseq (.congOp H.congOp a I.flip.unit e (F := P) hside hex heta) hpre)
    (.law H.law (Ty := fun _ => False) (.ax (H.discard L r P)) (fun _ hf => hf.elim) hop h)

theorem proof_choice_swap {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice r r') (CTm.choice r' r) P) :=
  .law H.law (Ty := fun _ => False) (.ax (H.swap L r r' P)) (fun _ hf => hf.elim)
    (proof_choice H h h') (proof_choice H h' h)

theorem proof_choice_assoc {P : CAssn T Γ} {r₁ r₂ r₃ : CTm T Γ ξ l .reg} {ε₁ ε₂ ε₃ : 𝓔.E Γ}
    (h₁ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₁ P ε₁)) (h₂ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₂ P ε₂))
    (h₃ : CDerOn 𝒪 𝓔 Ax R (.reg .part L r₃ P ε₃)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (CTm.choice (CTm.choice r₁ r₂) r₃)
      (CTm.choice r₁ (CTm.choice r₂ r₃)) P) :=
  .law H.law (Ty := fun _ => False) (.ax (H.assoc L r₁ r₂ r₃ P)) (fun _ hf => hf.elim)
    (proof_choice H (proof_choice H h₁ h₂) h₃) (proof_choice H h₁ (proof_choice H h₂ h₃))

theorem proof_le_trans {P : CAssn T Γ} {r r' r'' : CTm T Γ ξ l .reg} {ε ε' ε'' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε'))
    (h'' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r'' P ε''))
    (h₁ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r' P)) (h₂ : CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' r'' P)) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r r'' P) :=
  .transReg H.trans (proof_congChoice H (.reflReg H.refl h) (.symmReg H.symm h₂))
    (.transReg H.trans (.symmReg H.symm (proof_choice_assoc H h h' h''))
      (.transReg H.trans (proof_congChoice H h₁ (.reflReg H.refl h'')) h₂))

theorem proof_le_choice_right {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L r P ε)) (h' : CDerOn 𝒪 𝓔 Ax R (.reg .part L r' P ε')) :
    CDerOn 𝒪 𝓔 Ax R (Vff77e904.Ref.CJudg.le b L r' (CTm.choice r r') P) :=
  .transReg H.trans (proof_congChoice H (.reflReg H.refl h') (proof_choice_swap H h h'))
    (.transReg H.trans (.symmReg H.symm (proof_choice_assoc H h' h' h))
      (.transReg H.trans (proof_congChoice H (proof_choice_idem H h') (.reflReg H.refl h))
        (proof_choice_swap H h' h)))

end CDerOn

end Ref

end SSA.Va743ddf4
