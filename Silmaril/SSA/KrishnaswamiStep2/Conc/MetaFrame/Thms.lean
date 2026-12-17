module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaFrame.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.MetaFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFrame.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- What (S5) says of a judgement, in one form for the four. -/
theorem CJudg.FrameOK.apply {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : j.FrameOK 𝒪 Ax R)
    (F : CAssn T j.ctx) : CDerOn 𝒪 𝓔 Ax R (j.star F) :=
  CJudg.FrameOK.proof_apply h F

local macro "ok " h:ident : term =>
  `((⟨$h, by decide, by decide, by decide, by decide⟩ : CRuleD16.NoFrame _ _ _))

/-- (S5), in the form of the induction. -/
theorem CDerOn.frameOK {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
       (hlaw : ∀ b, R b .law → CLaw.FrameClosed 𝓔 Ax) (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)
    (h : CDerOn 𝒪 𝓔 Ax R j) : j.FrameOK 𝒪 Ax (CRuleD16.NoFrame R) :=
  CDerOn.proof_frameOK hlaw hW h

/-- A judgement beside the empty frame is the judgement. -/
theorem CJudg.star_emp : (j : CJudg T 𝓔) → j.star Assn.emp = j :=
  CJudg.proof_star_emp

section Statements

variable {R : Bool → CRuleD16 → Prop} (hlaw : ∀ b, R b .law → CLaw.FrameClosed 𝓔 Ax)
  (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)

include hlaw hW

/-- frame is admissible in the system without it: for typing and for equations. -/
theorem CDerOn.frame {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (F : CAssn T j.ctx) :
    CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) (j.star F) :=
  (h.frameOK hlaw hW).apply F

theorem CDerOn.noFrame {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) j := by
  have h' := h.frame hlaw hW Assn.emp
  rwa [CJudg.star_emp] at h'

omit hlaw hW in
/-- **(S5), for typing without `eq-effect`**: for a set of rules without `eq-effect`, a typing
derivable with the rules is derivable without `frame`.  No hypothesis on the laws: the derivation
has no equation. -/
theorem CDerOn.noFrame_typing (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy) : CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) j :=
  ((h.typing hE hE' hj).noFrame (fun _ h => absurd h.2 (by decide))
    fun _ h => absurd h.2 (by decide)).mono
    fun _ _ hc => ⟨hc.1.1, hc.2⟩

end Statements

end Ref

end SSA.Vff77e904
