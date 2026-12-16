module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaFrame.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFrame.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- A label term that keeps the names of `M` keeps those of `M ∗ F`, by (W1): the names of a part
of `M` are among those of the part beside a part of `F`. -/
theorem CTm.KeepsNames.star (hW1 : NomSepAlg.W1 𝔸 W) {m m' : S.LTy} {h : CTm T Γ ξ m' (.lab m)}
    {M : LTyR T.parts Γ m} (hk : h.KeepsNames M) (F : CAssn T Γ) : h.KeepsNames (M.star F) :=
  CTm.KeepsNames.proof_star hW1 hk F

/-- (S5), in the form of the induction. -/
theorem CDerOn.frameOK {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
       (hlaw : ∀ b, R b .law → CLaw.FrameClosed 𝓔 Ax) (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)
    (h : CDerOn Sg 𝓔 Ax R j) : j.FrameOK Sg Ax (CRuleD16.NoFrame R) :=
  CDerOn.proof_frameOK hlaw hW h

/-- A judgement beside the empty frame is the judgement. -/
theorem CJudg.star_emp : (j : CJudg T 𝓔) → j.star Assn.emp = j :=
  CJudg.proof_star_emp

section Statements

variable {R : Bool → CRuleD16 → Prop} (hlaw : ∀ b, R b .law → CLaw.FrameClosed 𝓔 Ax)
  (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)

include hlaw hW

/-- frame is admissible in the system without it: for typing and for equations. -/
theorem CDerOn.frame {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (F : CAssn T j.ctx) :
    CDerOn Sg 𝓔 Ax (CRuleD16.NoFrame R) (j.star F) :=
  (h.frameOK hlaw hW).apply F

/-- frame, for a region, is admissible in the system without it. -/
theorem CDerOn.frame_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (F : CAssn T Γ) :
    CDerOn Sg 𝓔 Ax (CRuleD16.NoFrame R) (.reg μ (L.star F) r (P.star F) ε) :=
  h.frameOK hlaw hW F

/-- frame, for a label term, is admissible in the system without it. -/
theorem CDerOn.frame_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (F : CAssn T Γ) : CDerOn Sg 𝓔 Ax (CRuleD16.NoFrame R) (.lab μ (L.star F) t (M.star F)) :=
  h.frameOK hlaw hW F

/-- frame, for an equation of regions, is admissible in the system without it. -/
theorem CDerOn.frame_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (F : CAssn T Γ) :
    CDerOn Sg 𝓔 Ax (CRuleD16.NoFrame R) (.eqReg b (L.star F) r r' (P.star F)) :=
  h.frameOK hlaw hW F

/-- frame, for an equation of label terms, is admissible in the system without it. -/
theorem CDerOn.frame_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M))
    (F : CAssn T Γ) : CDerOn Sg 𝓔 Ax (CRuleD16.NoFrame R) (.eqLab b (L.star F) t t' (M.star F)) :=
  h.frameOK hlaw hW F

/-- **(S5) Frame is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `frame`.  Where `R` has the rule `law`,
the laws are closed under frame; where `R` has the rule `fix-unif` for names, the model has (W1),
so that a term that keeps the names of `M` keeps those of `M ∗ F`. -/
theorem CDerOn.noFrame {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    CDerOn Sg 𝓔 Ax (CRuleD16.NoFrame R) j := by
  have h' := h.frame hlaw hW Assn.emp
  rwa [CJudg.star_emp] at h'

omit hlaw hW in
/-- **(S5), for typing without `eq-effect`**: for a set of rules without `eq-effect`, a typing
derivable with the rules is derivable without `frame`.  No hypothesis on the laws: the derivation
has no equation. -/
theorem CDerOn.noFrame_typing (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy) : CDerOn Sg 𝓔 Ax (CRuleD16.NoFrame R) j :=
  ((h.typing hE hE' hj).noFrame (fun _ h => absurd h.2 (by decide))
    fun _ h => absurd h.2 (by decide)).mono
    fun _ _ hc => ⟨hc.1.1, hc.2⟩

omit hlaw hW in
/-- (S5), for all the rules: a judgement is derivable if and only if it is derivable without
`frame`, if the laws are closed under frame and the model has (W1). -/
theorem cDer_iff_noFrame (hlaw : CLaw.FrameClosed 𝓔 Ax) (hW1 : NomSepAlg.W1 𝔸 W)
    {j : CJudg T 𝓔} :
    CDer Sg 𝓔 Ax j ↔ CDerOn Sg 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  ⟨fun h => (h.toOn.noFrame (fun _ _ => hlaw) fun _ _ => hW1).mono fun _ _ hc => hc.2,
    CDerOn.toCDer⟩

end Statements

end Ref

end SSA.Designated
