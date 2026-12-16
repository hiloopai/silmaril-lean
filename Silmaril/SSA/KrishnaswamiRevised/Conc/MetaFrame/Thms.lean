module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaFrame.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFrame.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- (S5), in the form of the induction. -/
theorem CDerOnRev.frameOK {R : CRuleRev → Prop} {j : CJudgRev T 𝓔}
       (hlaw : R .law → CLawRev.FrameClosed 𝓔 Ax)
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.FrameOK Sg Ax (CRuleRev.NoFrame R) :=
  CDerOnRev.proof_frameOK hlaw h

/-- A judgement beside the empty frame is the judgement. -/
theorem CJudgRev.star_emp : (j : CJudgRev T 𝓔) → j.star Assn.emp = j :=
  CJudgRev.proof_star_emp

section Statements

variable {R : CRuleRev → Prop} (hlaw : R .law → CLawRev.FrameClosed 𝓔 Ax)

include hlaw

/-- frame is admissible in the system without it: for typing and for equations. -/
theorem CDerOnRev.frame {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) (F : CAssn T j.ctx) :
    CDerOnRev Sg 𝓔 Ax (CRuleRev.NoFrame R) (j.star F) :=
  (h.frameOK hlaw).apply F

/-- frame, for a region, is admissible in the system without it. -/
theorem CDerOnRev.frame_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε)) (F : CAssn T Γ) :
    CDerOnRev Sg 𝓔 Ax (CRuleRev.NoFrame R) (.reg μ (L.star F) r (P.star F) ε) :=
  h.frameOK hlaw F

/-- frame, for a label term, is admissible in the system without it. -/
theorem CDerOnRev.frame_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M))
    (F : CAssn T Γ) : CDerOnRev Sg 𝓔 Ax (CRuleRev.NoFrame R) (.lab μ (L.star F) t (M.star F)) :=
  h.frameOK hlaw F

/-- frame, for an equation of regions, is admissible in the system without it. -/
theorem CDerOnRev.frame_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} (h : CDerOnRev Sg 𝓔 Ax R (.eqReg b L r r' P)) (F : CAssn T Γ) :
    CDerOnRev Sg 𝓔 Ax (CRuleRev.NoFrame R) (.eqReg b (L.star F) r r' (P.star F)) :=
  h.frameOK hlaw F

/-- frame, for an equation of label terms, is admissible in the system without it. -/
theorem CDerOnRev.frame_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOnRev Sg 𝓔 Ax R (.eqLab b L t t' M))
    (F : CAssn T Γ) : CDerOnRev Sg 𝓔 Ax (CRuleRev.NoFrame R) (.eqLab b (L.star F) t t' (M.star F)) :=
  h.frameOK hlaw F

/-- **(S5) Frame is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `frame`.  Where `R` has the rule `law`,
the laws are closed under frame. -/
theorem CDerOnRev.noFrame {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) :
    CDerOnRev Sg 𝓔 Ax (CRuleRev.NoFrame R) j := by
  have h' := h.frame hlaw Assn.emp
  rwa [CJudgRev.star_emp] at h'

omit hlaw in
/-- **(S5), for typing without `eq-effect`**: for a set of rules without `eq-effect`, a typing
derivable with the rules is derivable without `frame`.  No hypothesis on the laws: the derivation
has no equation. -/
theorem CDerOnRev.noFrame_typing (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) (hj : j.IsTy) : CDerOnRev Sg 𝓔 Ax (CRuleRev.NoFrame R) j :=
  ((h.typing hE hE' hj).noFrame fun h => absurd h.2 (by decide)).mono
    fun _ hc => ⟨hc.1.1, hc.2⟩

omit hlaw in
/-- (S5), for all the rules: a judgement is derivable if and only if it is derivable without
`frame`, if the laws are closed under frame. -/
theorem cDer_iff_noFrameRev (hlaw : CLawRev.FrameClosed 𝓔 Ax) {j : CJudgRev T 𝓔} :
    CDerRev Sg 𝓔 Ax j ↔ CDerOnRev Sg 𝓔 Ax
      (fun c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  ⟨fun h => (h.toOn.noFrame fun _ => hlaw).mono fun _ hc => hc.2, CDerOnRev.toCDer⟩

end Statements

end Ref

end SSA
