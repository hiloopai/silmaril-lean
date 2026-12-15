module

public import Silmaril.SSA.Krishnaswami.Conc.MetaFrame.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFrame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- (S5), in the form of the induction. -/
theorem CDerOn.frameOK {R : CRule → Prop} {j : CJudg T 𝓔}
       (hlaw : R .law → CLaw.FrameClosed 𝓔 Ax)
    (h : CDerOn Sg 𝓔 Ax R j) : j.FrameOK Sg Ax (CRule.NoFrame R) :=
  CDerOn.proof_frameOK hlaw h

/-- A judgement beside the empty frame is the judgement. -/
theorem CJudg.star_emp : (j : CJudg T 𝓔) → j.star Assn.emp = j :=
  CJudg.proof_star_emp

section Statements

variable {R : CRule → Prop} (hlaw : R .law → CLaw.FrameClosed 𝓔 Ax)

include hlaw

/-- frame is admissible in the system without it: for typing and for equations. -/
theorem CDerOn.frame {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (F : CAssn T j.ctx) :
    CDerOn Sg 𝓔 Ax (CRule.NoFrame R) (j.star F) :=
  (h.frameOK hlaw).apply F

/-- frame, for a region, is admissible in the system without it. -/
theorem CDerOn.frame_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (F : CAssn T Γ) :
    CDerOn Sg 𝓔 Ax (CRule.NoFrame R) (.reg μ (L.star F) r (P.star F) ε) :=
  h.frameOK hlaw F

/-- frame, for a label term, is admissible in the system without it. -/
theorem CDerOn.frame_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (F : CAssn T Γ) : CDerOn Sg 𝓔 Ax (CRule.NoFrame R) (.lab μ (L.star F) t (M.star F)) :=
  h.frameOK hlaw F

/-- frame, for an equation of regions, is admissible in the system without it. -/
theorem CDerOn.frame_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (F : CAssn T Γ) :
    CDerOn Sg 𝓔 Ax (CRule.NoFrame R) (.eqReg b (L.star F) r r' (P.star F)) :=
  h.frameOK hlaw F

/-- frame, for an equation of label terms, is admissible in the system without it. -/
theorem CDerOn.frame_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M))
    (F : CAssn T Γ) : CDerOn Sg 𝓔 Ax (CRule.NoFrame R) (.eqLab b (L.star F) t t' (M.star F)) :=
  h.frameOK hlaw F

/-- **(S5) Frame is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `frame`.  Where `R` has the rule `law`,
the laws are closed under frame. -/
theorem CDerOn.noFrame {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    CDerOn Sg 𝓔 Ax (CRule.NoFrame R) j := by
  have h' := h.frame hlaw Assn.emp
  rwa [CJudg.star_emp] at h'

omit hlaw in
/-- **(S5), for typing without `eq-effect`**: for a set of rules without `eq-effect`, a typing
derivable with the rules is derivable without `frame`.  No hypothesis on the laws: the derivation
has no equation. -/
theorem CDerOn.noFrame_typing (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy) : CDerOn Sg 𝓔 Ax (CRule.NoFrame R) j :=
  ((h.typing hE hE' hj).noFrame fun h => absurd h.2 (by decide)).mono
    fun _ hc => ⟨hc.1.1, hc.2⟩

omit hlaw in
/-- (S5), for all the rules: a judgement is derivable if and only if it is derivable without
`frame`, if the laws are closed under frame. -/
theorem cDer_iff_noFrame (hlaw : CLaw.FrameClosed 𝓔 Ax) {j : CJudg T 𝓔} :
    CDer Sg 𝓔 Ax j ↔ CDerOn Sg 𝓔 Ax
      (fun c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  ⟨fun h => (h.toOn.noFrame fun _ => hlaw).mono fun _ hc => hc.2, CDerOn.toCDer⟩

end Statements

end Ref

end SSA
