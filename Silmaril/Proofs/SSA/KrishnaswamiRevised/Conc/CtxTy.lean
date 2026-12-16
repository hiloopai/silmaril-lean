module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.CtxTy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxTy.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

variable {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {L' : LTyR T.parts Γ' l'}
  {P' : CAssn T Γ'}

theorem CCtxDerRev.proof_mono {R R₂ : CRuleRev → Prop} (hR : ∀ c, R c → R₂ c) {J : CCtxJ T Γ' l'}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) : CCtxDerRev Sg 𝓔 Ax R₂ L' P' J := by
  induction h with
  | hole => exact .hole
  | conseq _ hP ih => exact .conseq ih hP
  | narrowReg _ hL ih => exact .narrowReg ih hL
  | or _ _ ih ih' => exact .or ih ih'
  | bot => exact .bot
  | ex _ ih => exact .ex ih
  | meet _ _ ih ih' => exact .meet ih ih'
  | exLab _ ih => exact .exLab ih
  | frameReg _ F ih => exact .frameReg ih F
  | effReg _ hL ih => exact .effReg ih hL
  | subLab _ hM ih => exact .subLab ih hM
  | narrowLab _ hL ih => exact .narrowLab ih hL
  | frameLab _ F ih => exact .frameLab ih F
  | effLab _ hL hM ih => exact .effLab ih hL hM
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pairL _ hs ih => exact .pairL ih (hs.mono hR)
  | pairR hs _ ih => exact .pairR (hs.mono hR) ih
  | lam φ _ ih => exact .lam φ ih
  | fixL _ hs ih => exact .fixL ih (hs.mono hR)
  | fixR hs _ ih => exact .fixR (hs.mono hR) ih
  | sletLabL _ hs ih => exact .sletLabL ih (hs.mono hR)
  | sletLabR hs _ ih => exact .sletLabR (hs.mono hR) ih
  | app _ v ih => exact .app ih v
  | let_ _ ih => exact .let_ ih
  | letpair _ ih => exact .letpair ih
  | op v e _ ih => exact .op v e ih
  | opFresh v e hf _ ih => exact .opFresh v e hf ih
  | caseL _ hs ih => exact .caseL ih (hs.mono hR)
  | caseR hs _ ih => exact .caseR (hs.mono hR) ih
  | sletRegL _ hs ih => exact .sletRegL ih (hs.mono hR)
  | sletRegR hs _ ih => exact .sletRegR (hs.mono hR) ih
  | inhale _ ih => exact .inhale ih
  | exhale e hd _ ih => exact .exhale e hd ih
  | observe e hf _ ih => exact .observe e hf ih
  | new _ ih => exact .new ih
  | forkL hP _ hs ih => exact .forkL hP ih (hs.mono hR)
  | forkR hP hs _ ih => exact .forkR hP (hs.mono hR) ih
  | join _ ih => exact .join ih
  | detach he _ ih => exact .detach he ih
  | newlock hP _ ih => exact .newlock hP ih
  | acquire _ ih => exact .acquire ih
  | release _ ih => exact .release ih
  | destroy _ ih => exact .destroy ih

theorem CCtxDerRev.proof_cong_aux {R R₂ : CRuleRev → Prop} (hR : ∀ c, R c → R₂ c)
    (hEq : ∀ c, c.isEq = true → R₂ c) (hq : R₂ .conseq) (hlaw : CLawRev.SubstClosed 𝓔 Ax)
    {b : Bool} {J : CCtxJ T Γ' l'} (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' l' .reg}, CDerOnRev Sg 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      CDerOnRev Sg 𝓔 Ax R₂ ((J.eq r r').judgRev b) := by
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
  | @ex Γ' l' L' P' Γ l L A C P _ ih =>
    intro r r' he
    have h₁ := ih (he.ren hq (fun _ => hEq _ rfl) (fun _ => hlaw) (C.renHole (Ren.wk (A := A))))
    have h₂ : CDerOnRev Sg 𝓔 Ax R₂ (.eqReg b L.wk (C.plug r).wk (C.plug r').wk P) := by
      rw [show (C.plug r).wk (A := A) = _ from CCtx.plug_ren C r Ren.wk,
        show (C.plug r').wk (A := A) = _ from CCtx.plug_ren C r' Ren.wk]
      exact h₁
    exact .eqEx (hEq _ rfl) h₂
  | meet _ _ ih ih2 =>
    intro r r' he
    exact .eqMeet (hEq _ rfl) (ih he) (ih2 he)
  | @exLab Γ' l' L' P' Γ l k L A C M _ ih =>
    intro r r' he
    have h₁ := ih (he.ren hq (fun _ => hEq _ rfl) (fun _ => hlaw) (C.renHole (Ren.wk (A := A))))
    have h₂ : CDerOnRev Sg 𝓔 Ax R₂ (.eqLab b L.wk (C.plug r).wk (C.plug r').wk M) := by
      rw [show (C.plug r).wk (A := A) = _ from CCtx.plug_ren C r Ren.wk,
        show (C.plug r').wk (A := A) = _ from CCtx.plug_ren C r' Ren.wk]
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
  | op v e _ ih =>
    intro r r' he
    exact .congOp (hEq _ rfl) v e (ih he)
  | opFresh v e hf _ ih =>
    intro r r' he
    exact .congOpFresh (hEq _ rfl) v e hf (ih he)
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
  | inhale _ ih =>
    intro r r' he
    exact .congInhale (hEq _ rfl) (ih he)
  | exhale e hd _ ih =>
    intro r r' he
    exact .congExhale (hEq _ rfl) e hd (ih he)
  | observe e hf _ ih =>
    intro r r' he
    exact .congObserve (hEq _ rfl) e hf (ih he)
  | new _ ih =>
    intro r r' he
    exact .congNew (hEq _ rfl) (ih he)
  | forkL hP _ hs ih =>
    intro r r' he
    exact .congFork (hEq _ rfl) hP (ih he) (.reflReg (hEq _ rfl) (hs.mono hR))
  | forkR hP hs _ ih =>
    intro r r' he
    exact .congFork (hEq _ rfl) hP (.reflReg (hEq _ rfl) (hs.mono hR)) (ih he)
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

end Ref

end SSA
