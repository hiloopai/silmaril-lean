module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Le.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

namespace Graded.CDerOn

variable (H : Graded.ChoiceRules Sg 𝓔 Ax R b)

include H

theorem proof_choice {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (CTm9BA.choice r r') P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) (𝓔.join ε ε'))) := by
  obtain ⟨e, hpre, hpost⟩ := H.spec ξ P
  refine .conseq H.conseq .part (.op H.op .part I.flip.unit e (F := P) ?_) hpre
  rw [𝓔.wk_join]
  refine .case H.case .part ?_ ?_
  · exact .conseq H.conseq .part
      (((h.wk_reg H.conseq H.fresh H.lawSubst _).wk_reg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)
  · exact .conseq H.conseq .part
      (((h'.wk_reg H.conseq H.fresh H.lawSubst _).wk_reg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)

theorem proof_congChoice {P : CAssnD16 T Γ} {r₁ r₁' r₂ r₂' : CTm9BA T Γ ξ l .reg}
    (h₁ : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r₁ r₁' P)) (h₂ : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r₂ r₂' P)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice r₁ r₂) (CTm9BA.choice r₁' r₂') P) := by
  obtain ⟨e, hpre, hpost⟩ := H.spec ξ P
  refine .eqConseq H.eqConseq (.congOp H.congOp I.flip.unit e (F := P) ?_) hpre
  refine .congCase H.congCase ?_ ?_
  · exact .eqConseq H.eqConseq
      (((h₁.wk_eqReg H.conseq H.fresh H.lawSubst _).wk_eqReg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)
  · exact .eqConseq H.eqConseq
      (((h₂.wk_eqReg H.conseq H.fresh H.lawSubst _).wk_eqReg H.conseq H.fresh H.lawSubst _))
      (entails_branch hpost)

theorem proof_choice_idem {P : CAssnD16 T Γ} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice r r) r P) := by
  obtain ⟨e, hpre, hpost⟩ := H.spec ξ P
  have hw := h.wk_reg H.conseq H.fresh H.lawSubst (S.etrg I.flip.op)
  have hww := hw.wk_reg H.conseq H.fresh H.lawSubst (Ty.unit : S.Ty)
  -- the two typings of `+-η`, at the postcondition of `flip`
  have hcase : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L.wk (.case I.flip.scrut r.wk.wk r.wk.wk)
      ((liftAD16 T ((Sg.sp I.flip.op).postAt (I.flip.unit (Γ := ξ.ctx)).lg e)).star P.wk)
      (𝓔.join (𝓔.wk ε) (𝓔.wk ε))) :=
    .case H.case .part (.conseq H.conseq .part hww (entails_branch hpost))
      (.conseq H.conseq .part hww (entails_branch hpost))
  have hone : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L.wk r.wk
      ((liftAD16 T ((Sg.sp I.flip.op).postAt (I.flip.unit (Γ := ξ.ctx)).lg e)).star P.wk)
      (𝓔.wk ε)) := .conseq H.conseq .part hw hpost
  have heta : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L.wk (.case I.flip.scrut r.wk.wk r.wk.wk) r.wk
      ((liftAD16 T ((Sg.sp I.flip.op).postAt (I.flip.unit (Γ := ξ.ctx)).lg e)).star P.wk)) := by
    have key := Graded.CDerOn.sumEta H.sumEta (v := I.flip.scrut)
      (r := (r.wk (A := S.etrg I.flip.op)).wk (A := Ty.sum .unit .unit))
      (by rw [CTm9BA.wk_substTop, CTm9BA.wk_substTop]; exact hcase)
      (by rw [CTm9BA.wk_subst₁]; exact hone)
    rwa [CTm9BA.wk_substTop, CTm9BA.wk_substTop, CTm9BA.wk_subst₁] at key
  have hop : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (.op I.flip.op I.flip.unit r.wk) P
      (𝓔.seq (𝓔.act I.flip.op (I.flip.unit (Γ := ξ.ctx)).lg) ε)) :=
    .conseq H.conseq .part (.op H.op .part I.flip.unit e (F := P) hone) hpre
  exact .transReg H.trans
    (.eqConseq H.eqConseq (.congOp H.congOp I.flip.unit e (F := P) heta) hpre)
    (.law H.law (Ty := fun _ => False) (.ax (H.discard L r P)) (fun _ hf => hf.elim) hop h)

theorem proof_choice_swap {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice r r') (CTm9BA.choice r' r) P) :=
  .law H.law (Ty := fun _ => False) (.ax (H.swap L r r' P)) (fun _ hf => hf.elim)
    (proof_choice H h h') (proof_choice H h' h)

theorem proof_choice_assoc {P : CAssnD16 T Γ} {r₁ r₂ r₃ : CTm9BA T Γ ξ l .reg} {ε₁ ε₂ ε₃ : 𝓔.E Γ}
    (h₁ : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r₁ P ε₁)) (h₂ : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r₂ P ε₂))
    (h₃ : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r₃ P ε₃)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (CTm9BA.choice (CTm9BA.choice r₁ r₂) r₃)
      (CTm9BA.choice r₁ (CTm9BA.choice r₂ r₃)) P) :=
  .law H.law (Ty := fun _ => False) (.ax (H.assoc L r₁ r₂ r₃ P)) (fun _ hf => hf.elim)
    (proof_choice H (proof_choice H h₁ h₂) h₃) (proof_choice H h₁ (proof_choice H h₂ h₃))

theorem proof_le_choice_right {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε')) :
    Graded.CDerOn Sg 𝓔 Ax R (Graded.CJudg.le b L r' (CTm9BA.choice r r') P) :=
  .transReg H.trans (proof_congChoice H (.reflReg H.refl h') (proof_choice_swap H h h'))
    (.transReg H.trans (.symmReg H.symm (proof_choice_assoc H h' h' h))
      (.transReg H.trans (proof_congChoice H (proof_choice_idem H h') (.reflReg H.refl h))
        (proof_choice_swap H h' h)))

end Graded.CDerOn

end Ref

end SSA
