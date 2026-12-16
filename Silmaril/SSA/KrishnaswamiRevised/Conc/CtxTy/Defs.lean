module

public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxTy.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

/-- **The typing of a context.**  `CCtxDer Sg 𝓔 Ax R L' P' J`: the context of `J` has the type of
`J` when its hole is `Γ' | k' : L' ⊢ − : P'`.  A subterm without the hole is typed with the rules in
`R`, in the partial mode. -/
inductive CCtxDerRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (R : CRuleRev → Prop) :
    {Γ' : Ctx S} → {l' : S.LTy} → LTyR T.parts Γ' l' → CAssn T Γ' → CCtxJ T Γ' l' → Prop
  /-- the hole -/
  | hole {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L' .hole P')
  -- the rules that are not about the terms (equations.md 4.3)
  | conseq {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P P₂ : CAssn T Γ} : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P) → P₂.Entails P →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P₂)
  | narrowReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L L₂ : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T Γ} : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P) → SubDRev L₂ L →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | or {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P P₂ : CAssn T Γ} : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P₂) → CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C (P.or P₂))
  | bot {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C .bot)
  | frameReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T Γ} : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P) → (F : CAssn T Γ) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg (L.star F) C (P.star F))
  | effReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L L₂ : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T Γ} : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P) →
      L.set Fx.none = L₂.set Fx.none → CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | subLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M) → SubDRev M M₂ →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M₂)
  | narrowLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L L₂ : LTyR T.parts Γ l}
      {C : CCtx T Γ' l' Γ l (.lab k)} {M : LTyR T.parts Γ k} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M) → SubDRev L₂ L → CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L₂ C M)
  | frameLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M) → (F : CAssn T Γ) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab (L.star F) C (M.star F))
  | effLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L L₂ : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M) →
      L.set Fx.none = L₂.set Fx.none → M.set Fx.none = M₂.set Fx.none →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L₂ C M₂)
  /-- intersection of label types -/
  | meet {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M₂) → CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C (M.meet M₂))
  /-- `∃` for a label type: as `ex` -/
  | exLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {C : CCtx T Γ' l' Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k} :
      CCtxDerRev Sg 𝓔 Ax R (L'.ren (C.renHole (Ren.wk (A := A)))) (P'.ren (C.renHole Ren.wk))
        (.lab L.wk (C.ren Ren.wk) M) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M.ex)
  /-- `∃`: the context is weakened by the variable, and the type of its hole with it -/
  | ex {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T (A :: Γ)} :
      CCtxDerRev Sg 𝓔 Ax R (L'.ren (C.renHole (Ren.wk (A := A)))) (P'.ren (C.renHole Ren.wk))
        (.reg L.wk (C.ren Ren.wk) P) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P.ex)
  -- the frames (equations.md 4.4)
  | fst {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab (.prod k k₂))} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.fst C) M₁)
  | snd {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab (.prod k k₂))} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.snd C) M₂)
  | pairL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab k)} {s : CTm T Γ l (.lab k₂)} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M₁) → CDerOnRev Sg 𝓔 Ax R (.lab .part L s M₂) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.pairL C s) (.prod M₁ M₂))
  | pairR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {t : CTm T Γ l (.lab k)} {C : CCtx T Γ' l' Γ l (.lab k₂)} :
      CDerOnRev Sg 𝓔 Ax R (.lab .part L t M₁) → CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M₂) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.pairR t C) (.prod M₁ M₂))
  | lam {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {C : CCtx T Γ' l' (A :: Γ) l .reg} (φ : Fx) : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C P) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.lam C) (.arr A P φ))
  | fixL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab k)}
      {t : CTm T Γ (.prod k k₂) (.lab k₂)} : CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C K) →
      CDerOnRev Sg 𝓔 Ax R (.lab .part (.prod K M) t M) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.fixL C t) M)
  | fixR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k₂} {s : CTm T Γ l (.lab k)}
      {C : CCtx T Γ' l' Γ (.prod k k₂) (.lab k₂)} : CDerOnRev Sg 𝓔 Ax R (.lab .part L s K) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab (.prod K M) C M) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.fixR s C) M)
  | sletLabL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab k)} {s : CTm T Γ k (.lab k₂)} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOnRev Sg 𝓔 Ax R (.lab .part M s K) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.sletL C s) K)
  | sletLabR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k₂} {t : CTm T Γ l (.lab k)} {C : CCtx T Γ' l' Γ k (.lab k₂)} :
      CDerOnRev Sg 𝓔 Ax R (.lab .part L t M) → CCtxDerRev Sg 𝓔 Ax R L' P' (.lab M C K) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L (.sletR t C) K)
  | app {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {φ : Fx} {C : CCtx T Γ' l' Γ l (.lab (.arr A))} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C (.arr A P φ)) → (v : Tm S .pure Γ A) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.app C v) (P.subst v))
  | let_ {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ A} {C : CCtx T Γ' l' (A :: Γ) l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.eqTop v))) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.let_ v C) P)
  | letpair {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.prod A B)} {C : CCtx T Γ' l' (B :: A :: Γ) l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk.wk C (P.wk.wk.and (Assn.pairTop v))) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.letpair v C) P)
  | op {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {C : CCtx T Γ' l' (S.etrg f :: Γ) l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C ((liftA T ((Sg.sp f).postAt v e)).star F.wk)) →
      CCtxDerRev Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftA T ((Sg.sp f).preAt v e)).star F))
  | opFresh {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {C : CCtx T Γ' l' (S.etrg f :: Γ) l .reg} : Sg.fresh f →
      CCtxDerRev Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftA T ((Sg.sp f).postAt v e)).star F.wk).and Assn.fresh)) →
      CCtxDerRev Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftA T ((Sg.sp f).preAt v e)).star F))
  | caseL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.sum A B)} {C : CCtx T Γ' l' (A :: Γ) l .reg}
      {r₂ : CTm T (B :: Γ) l .reg} {ε : 𝓔.E (B :: Γ)} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.inlTop v))) →
      CDerOnRev Sg 𝓔 Ax R (.reg .part L.wk r₂ (P.wk.and (Assn.inrTop v)) ε) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.caseL v C r₂) P)
  | caseR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.sum A B)} {r₁ : CTm T (A :: Γ) l .reg}
      {C : CCtx T Γ' l' (B :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)} :
      CDerOnRev Sg 𝓔 Ax R (.reg .part L.wk r₁ (P.wk.and (Assn.inlTop v)) ε) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.inrTop v))) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.caseR v r₁ C) P)
  | sletRegL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {C : CCtx T Γ' l' Γ l (.lab k)} {u : CTm T Γ k .reg} {ε : 𝓔.E Γ} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOnRev Sg 𝓔 Ax R (.reg .part M u P ε) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.sletL C u) P)
  | sletRegR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {C : CCtx T Γ' l' Γ k .reg} :
      CDerOnRev Sg 𝓔 Ax R (.lab .part L t M) → CCtxDerRev Sg 𝓔 Ax R L' P' (.reg M C P) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.sletR t C) P)
  -- the frames of ghost code and of `new` (equations.md 4.8)
  | inhale {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {C : CCtx T Γ' l' (A :: Γ) l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C ((liftA T P).star F.wk)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.inhale A P C) F)
  | exhale {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {C : CCtx T Γ' l' (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C (F.wk.and (Assn.eqTop e))) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.exhale A P C) ((liftA T (P.subst e)).star F))
  | observe {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {C : CCtx T Γ' l' (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Functional) →
      CCtxDerRev Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.observe A P C) ((liftA T (P.subst e)).star F))
  | new {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {C : CCtx T Γ' l' (.base I.loc :: Γ) l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and Assn.fresh)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.new C) P)
  -- the frames of threads and locks (equations.md 4.12)
  | forkL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {C : CCtx T Γ' l' Γ (.arr .unit) .reg} {r₂ : CTm T (.base T.tid :: Γ) l .reg}
      {ε : 𝓔.E (.base T.tid :: Γ)} : (∀ γ, Precise T.sem (P.at γ)) →
      CCtxDerRev Sg 𝓔 Ax R L' P'
        (.reg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) C
          ((obsA T Γ Q.lv ∅).star P.assn)) →
      CDerOnRev Sg 𝓔 Ax R (.reg .part L.wk r₂ ((handle (.var .z) Q.wk).star F.wk) ε) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.forkL P Q C r₂) (P.assn.star F))
  | forkR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {c : CTm T Γ (.arr .unit) .reg} {C : CCtx T Γ' l' (.base T.tid :: Γ) l .reg}
      {ε : 𝓔.E Γ} : (∀ γ, Precise T.sem (P.at γ)) →
      CDerOnRev Sg 𝓔 Ax R
        (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
          ((obsA T Γ Q.lv ∅).star P.assn) ε) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L.wk C ((handle (.var .z) Q.wk).star F.wk)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.forkR P Q c C) (P.assn.star F))
  | join {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {C : CCtx T Γ' l' Γ l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C (Q.assn.star F)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.join v C) ((handle v Q).star F))
  | detach {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {C : CCtx T Γ' l' Γ l .reg} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C F) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.detach v C) ((handle v Q).star F))
  | newlock {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {C : CCtx T Γ' l' (.base T.lck :: Γ) l .reg} : (∀ γ, Precise T.sem (R₀.at γ)) →
      CCtxDerRev Sg 𝓔 Ax R L' P'
        (.reg L.wk C ((lockARev 1 one_pos (le_refl 1) (.var .z) R₀.wk).star F.wk)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.newlock R₀ C) (R₀.assn.star F))
  | acquire {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtx T Γ' l' Γ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C ((((obsA T Γ m (insert R₀.lv O)).star R₀.assn).star
        (heldARev x hx hx' v R₀)).star F)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.acquire v C)
        (((obsA T Γ m O).star (lockARev x hx hx' v R₀)).star F))
  | release {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtx T Γ' l' Γ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDerRev Sg 𝓔 Ax R L' P'
        (.reg L C (((obsA T Γ m (O.erase R₀.lv)).star (lockARev x hx hx' v R₀)).star F)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.release v C)
        ((((obsA T Γ m O).star R₀.assn).star (heldARev x hx hx' v R₀)).star F))
  | destroy {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtx T Γ' l' Γ l .reg} :
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C (R₀.assn.star F)) →
      CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L (.destroy v C)
        ((lockARev 1 one_pos (le_refl 1) v R₀).star F))

end Ref

end SSA
