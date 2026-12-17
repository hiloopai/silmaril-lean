module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaFrame.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.MetaFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFrame.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ}

/-- Absorb the added frame into a derivation using NoFrame R. -/
theorem CDerOn.frameOK {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.FrameClosed 𝓔 Ax) (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.FrameOK 𝒪 Ax (CRuleD16.NoFrame R) j :=
  CDerOn.proof_frameOK hlaw hW h

section Statements

variable {R : Bool → CRuleD16 → Prop} (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.FrameClosed 𝓔 Ax)
  (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)

include hlaw hW

theorem CDerOn.frame {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (F : CAssn T j.ctx) :
    CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) (j.star F) :=
  (h.frameOK hlaw hW).apply F

theorem CDerOn.frame_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (F : CAssn T Γ) :
    CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) (.reg μ (L.star F) r (P.star F) ε) :=
  h.frameOK hlaw hW F

theorem CDerOn.frame_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M))
    (F : CAssn T Γ) : CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) (.lab μ (L.star F) t (M.star F)) :=
  h.frameOK hlaw hW F

theorem CDerOn.frame_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P)) (F : CAssn T Γ) :
    CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) (.eqReg b (L.star F) r r' (P.star F)) :=
  h.frameOK hlaw hW F

theorem CDerOn.frame_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.eqLab b L t t' M))
    (F : CAssn T Γ) : CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) (.eqLab b (L.star F) t t' (M.star F)) :=
  h.frameOK hlaw hW F

theorem CDerOn.noFrame {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) j := by
  have h' := h.frame hlaw hW Assn.emp
  rwa [Vff77e904.Ref.CJudg.star_emp] at h'

omit hlaw hW in
theorem CDerOn.noFrame_typing (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy) : CDerOn 𝒪 𝓔 Ax (CRuleD16.NoFrame R) j :=
  ((h.typing hE hE' hj).noFrame (fun _ h => absurd h.2 (by decide))
    fun _ h => absurd h.2 (by decide)).mono
    fun _ _ hc => ⟨hc.1.1, hc.2⟩

omit hlaw hW in
theorem cDer_iff_noFrame (hlaw : Vff77e904.Ref.CLaw.FrameClosed 𝓔 Ax) (hW1 : NomSepAlg.W1 𝔸 W)
    {j : CJudg T 𝓔} :
    CDer 𝒪 𝓔 Ax j ↔ CDerOn 𝒪 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  ⟨fun h => (h.toOn.noFrame (fun _ _ => hlaw) fun _ _ => hW1).mono fun _ _ hc => hc.2,
    CDerOn.toCDer⟩

end Statements

end Ref

end SSA.V60339516
