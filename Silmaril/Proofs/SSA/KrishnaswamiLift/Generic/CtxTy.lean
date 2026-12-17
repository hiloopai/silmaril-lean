module

public import Silmaril.SSA.KrishnaswamiLift.Generic.CtxTy.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxTy.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}
variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}
variable {𝒪 : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {L' : LTyR T.parts Γ' l'}
  {P' : CAssn T Γ'}

theorem Proofs.CCtxDer.cong_aux {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
    {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CDerOn 𝒪 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      CDerOn 𝒪 𝓔 Ax R₂ (Vff77e904.Ref.CEqJ.judg b (J.eq r r')) := by
  induction h with
  | hole =>
    intro r r' he
    exact he
  | conseq _ hP ih =>
    intro r r' he
    exact .eqConseq (hEq _ rfl) (ih he) hP
  | narrowReg _ hL ih =>
    intro r r' he
    exact .eqNarrowReg (hEq _ rfl) (ih he) hL
  | or _ _ ih ih2 =>
    intro r r' he
    exact .eqOr (hEq _ rfl) (ih he) (ih2 he)
  | bot =>
    intro r r' he
    exact .eqBot (hEq _ rfl)
  | @ex Γ' ξ' l' L' P' Γ ξ l L A C P _ ih =>
    intro r r' he
    have h₁ := ih (he.ren hq hq' (fun _ _ => hlaw) (C.renHole (MRen.wkG (A := A))))
    have h₂ : CDerOn 𝒪 𝓔 Ax R₂ (.eqReg b L.wk (C.plug r).wkG (C.plug r').wkG P) := by
      rw [show (C.plug r).wkG (A := A) = _ from CCtx.plug_ren C r MRen.wkG,
        show (C.plug r').wkG (A := A) = _ from CCtx.plug_ren C r' MRen.wkG]
      exact h₁
    exact .eqEx (hEq _ rfl) h₂
  | meet _ _ ih ih2 =>
    intro r r' he
    exact .eqMeet (hEq _ rfl) (ih he) (ih2 he)
  | @exLab Γ' ξ' l' L' P' Γ ξ l k L A C M _ ih =>
    intro r r' he
    have h₁ := ih (he.ren hq hq' (fun _ _ => hlaw) (C.renHole (MRen.wkG (A := A))))
    have h₂ : CDerOn 𝒪 𝓔 Ax R₂ (.eqLab b L.wk (C.plug r).wkG (C.plug r').wkG M) := by
      rw [show (C.plug r).wkG (A := A) = _ from CCtx.plug_ren C r MRen.wkG,
        show (C.plug r').wkG (A := A) = _ from CCtx.plug_ren C r' MRen.wkG]
      exact h₁
    exact .eqExLab (hEq _ rfl) h₂
  | frameReg _ F ih =>
    intro r r' he
    exact .eqFrameReg (hEq _ rfl) (ih he) F
  | effReg _ hL ih =>
    intro r r' he
    exact .effReg (hEq _ rfl) (ih he) hL
  | subLab _ hM ih =>
    intro r r' he
    exact .eqSubLab (hEq _ rfl) (ih he) hM
  | narrowLab _ hL ih =>
    intro r r' he
    exact .eqNarrowLab (hEq _ rfl) (ih he) hL
  | frameLab _ F ih =>
    intro r r' he
    exact .eqFrameLab (hEq _ rfl) (ih he) F
  | effLab _ hL hM ih =>
    intro r r' he
    exact .effLab (hEq _ rfl) (ih he) hL hM
  | fst _ ih =>
    intro r r' he
    exact .congFst (hEq _ rfl) (ih he)
  | snd _ ih =>
    intro r r' he
    exact .congSnd (hEq _ rfl) (ih he)
  | pairL _ hs ih =>
    intro r r' he
    exact .congPair (hEq _ rfl) (ih he) (.reflLab (hEq _ rfl) (hs.mono hR))
  | pairR hs _ ih =>
    intro r r' he
    exact .congPair (hEq _ rfl) (.reflLab (hEq _ rfl) (hs.mono hR)) (ih he)
  | lam φ _ ih =>
    intro r r' he
    exact .congLam (hEq _ rfl) φ (ih he)
  | fixL _ hs ih =>
    intro r r' he
    exact .congFix (hEq _ rfl) (ih he) (.reflLab (hEq _ rfl) (hs.mono hR))
  | fixR hs _ ih =>
    intro r r' he
    exact .congFix (hEq _ rfl) (.reflLab (hEq _ rfl) (hs.mono hR)) (ih he)
  | sletLabL _ hs ih =>
    intro r r' he
    exact .congSletLab (hEq _ rfl) (ih he) (.reflLab (hEq _ rfl) (hs.mono hR))
  | sletLabR hs _ ih =>
    intro r r' he
    exact .congSletLab (hEq _ rfl) (.reflLab (hEq _ rfl) (hs.mono hR)) (ih he)
  | app _ v ih =>
    intro r r' he
    exact .congApp (hEq _ rfl) (ih he) v
  | let_ _ ih =>
    intro r r' he
    exact .congLet (hEq _ rfl) (ih he)
  | letpair _ ih =>
    intro r r' he
    exact .congLetpair (hEq _ rfl) (ih he)
  | op a v e hside hex _ ih =>
    intro r r' he
    exact .congOp (hEq _ rfl) a v e hside hex (ih he)
  | opFresh a v e hf hside hex _ ih =>
    intro r r' he
    exact .congOpFresh (hEq _ rfl) a v e hf hside hex (ih he)
  | caseL _ hs ih =>
    intro r r' he
    exact .congCase (hEq _ rfl) (ih he) (.reflReg (hEq _ rfl) (hs.mono hR))
  | caseR hs _ ih =>
    intro r r' he
    exact .congCase (hEq _ rfl) (.reflReg (hEq _ rfl) (hs.mono hR)) (ih he)
  | sletRegL _ hs ih =>
    intro r r' he
    exact .congSletReg (hEq _ rfl) (ih he) (.reflReg (hEq _ rfl) (hs.mono hR))
  | sletRegR hs _ ih =>
    intro r r' he
    exact .congSletReg (hEq _ rfl) (.reflLab (hEq _ rfl) (hs.mono hR)) (ih he)
  | observe e hf ho _ ih =>
    intro r r' he
    exact .congObserve (hEq _ rfl) e hf ho (ih he)
  | forkL hΦ hent hP _ hs ih =>
    intro r r' he
    exact .congFork (hEq _ rfl) hΦ hent hP (ih he) (.reflReg (hEq _ rfl) (hs.mono hR))
  | forkR hΦ hent hP hs _ ih =>
    intro r r' he
    exact .congFork (hEq _ rfl) hΦ hent hP (.reflReg (hEq _ rfl) (hs.mono hR)) (ih he)
  | join _ ih =>
    intro r r' he
    exact .congJoin (hEq _ rfl) (ih he)
  | detach hQ _ ih =>
    intro r r' he
    exact .congDetach (hEq _ rfl) hQ (ih he)
  | newlock hP _ ih =>
    intro r r' he
    exact .congNewlock (hEq _ rfl) hP (ih he)
  | acquire _ ih =>
    intro r r' he
    exact .congAcquire (hEq _ rfl) (ih he)
  | release _ ih =>
    intro r r' he
    exact .congRelease (hEq _ rfl) (ih he)
  | destroy _ ih =>
    intro r r' he
    exact .congDestroy (hEq _ rfl) (ih he)

end SSA.V2cf150ea.Ref
