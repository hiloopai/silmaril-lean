module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaFrame.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFrame.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-- A label term that keeps the names of `M` keeps those of `M ∗ F`, by (W1): the names of a part
of `M` are among those of the part beside a part of `F`. -/
theorem CTmD16.KeepsNames.star (hW1 : NomSepAlg.W1 𝔸 W) {m m' : S.LTy} {h : CTmD16 T Γ m' (.lab m)}
    {M : LTyRD16 T.parts Γ m} (hk : h.KeepsNames M) (F : CAssnD16 T Γ) : h.KeepsNames (M.star F) :=
  CTmD16.KeepsNames.proof_star hW1 hk F

/-- (S5), in the form of the induction. -/
theorem CDerOnD16.frameOK {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔}
       (hlaw : ∀ b, R b .law → CLawD16.FrameClosed 𝓔 Ax) (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.FrameOK Sg Ax (CRuleD16.NoFrame R) :=
  CDerOnD16.proof_frameOK hlaw hW h

/-- A judgement beside the empty frame is the judgement. -/
theorem CJudgD16.star_emp : (j : CJudgD16 T 𝓔) → j.star AssnD16.emp = j :=
  CJudgD16.proof_star_emp

section Statements

variable {R : Bool → CRuleD16 → Prop} (hlaw : ∀ b, R b .law → CLawD16.FrameClosed 𝓔 Ax)
  (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)

include hlaw hW

/-- frame is admissible in the system without it: for typing and for equations. -/
theorem CDerOnD16.frame {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) (F : CAssnD16 T j.ctx) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoFrame R) (j.star F) :=
  (h.frameOK hlaw hW).apply F

/-- frame, for a region, is admissible in the system without it. -/
theorem CDerOnD16.frame_reg {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) (F : CAssnD16 T Γ) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoFrame R) (.reg μ (L.star F) r (P.star F) ε) :=
  h.frameOK hlaw hW F

/-- frame, for a label term, is admissible in the system without it. -/
theorem CDerOnD16.frame_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M))
    (F : CAssnD16 T Γ) : CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoFrame R) (.lab μ (L.star F) t (M.star F)) :=
  h.frameOK hlaw hW F

/-- frame, for an equation of regions, is admissible in the system without it. -/
theorem CDerOnD16.frame_eqReg {b : Bool} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} (h : CDerOnD16 Sg 𝓔 Ax R (.eqReg b L r r' P)) (F : CAssnD16 T Γ) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoFrame R) (.eqReg b (L.star F) r r' (P.star F)) :=
  h.frameOK hlaw hW F

/-- frame, for an equation of label terms, is admissible in the system without it. -/
theorem CDerOnD16.frame_eqLab {b : Bool} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerOnD16 Sg 𝓔 Ax R (.eqLab b L t t' M))
    (F : CAssnD16 T Γ) : CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoFrame R) (.eqLab b (L.star F) t t' (M.star F)) :=
  h.frameOK hlaw hW F

/-- **(S5) Frame is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `frame`.  Where `R` has the rule `law`,
the laws are closed under frame; where `R` has the rule `fix-unif` for names, the model has (W1),
so that a term that keeps the names of `M` keeps those of `M ∗ F`. -/
theorem CDerOnD16.noFrame {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoFrame R) j := by
  have h' := h.frame hlaw hW AssnD16.emp
  rwa [CJudgD16.star_emp] at h'

omit hlaw hW in
/-- **(S5), for typing without `eq-effect`**: for a set of rules without `eq-effect`, a typing
derivable with the rules is derivable without `frame`.  No hypothesis on the laws: the derivation
has no equation. -/
theorem CDerOnD16.noFrame_typing (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) (hj : j.IsTy) : CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoFrame R) j :=
  ((h.typing hE hE' hj).noFrame (fun _ h => absurd h.2 (by decide))
    fun _ h => absurd h.2 (by decide)).mono
    fun _ _ hc => ⟨hc.1.1, hc.2⟩

omit hlaw hW in
/-- (S5), for all the rules: a judgement is derivable if and only if it is derivable without
`frame`, if the laws are closed under frame and the model has (W1). -/
theorem cDer_iff_noFrameD16 (hlaw : CLawD16.FrameClosed 𝓔 Ax) (hW1 : NomSepAlg.W1 𝔸 W)
    {j : CJudgD16 T 𝓔} :
    CDerD16 Sg 𝓔 Ax j ↔ CDerOnD16 Sg 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  ⟨fun h => (h.toOn.noFrame (fun _ _ => hlaw) fun _ _ => hW1).mono fun _ _ hc => hc.2,
    CDerOnD16.toCDer⟩

end Statements

end Ref

end SSA
