module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.CtxRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxTy.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- The forms of judgement for a context whose hole is at `Γ'` and `l'`. -/
inductive CCtxJ (T : ThrModel I 𝒩) (Γ' : Ctx S) (ξ' : Comp Γ') (l' : S.LTy) : Type
  /-- `Γ | k : L ⊢ C[−] : P` -/
  | reg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) (C : CCtx T Γ' ξ' l' Γ ξ l .reg)
      (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ C[−] : M` -/
  | lab {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyR T.parts Γ l)
      (C : CCtx T Γ' ξ' l' Γ ξ l (.lab k))
      (M : LTyR T.parts Γ k)

variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- The equation between `C[r]` and `C[r']`, at the type of the context. -/
@[reducible] def CCtxJ.eq (r r' : CTm T Γ' ξ' l' .reg) : CCtxJ T Γ' ξ' l' → CEqJ T
  | .reg L C P => .reg L (C.plug r) (C.plug r') P
  | .lab L C M => .lab L (C.plug r) (C.plug r') M

/-- **The typing of a context.**  `CCtxDer Sg 𝓔 Ax R L' P' J`: the context of `J` has the type of
`J` when its hole is `Γ' | k' : L' ⊢ − : P'`.  A subterm without the hole is typed with the rules in
`R`, in the partial mode. -/
inductive CCtxDer (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) :
    {Γ' : Ctx S} → {ξ' : Comp Γ'} → {l' : S.LTy} → LTyR T.parts Γ' l' → CAssn T Γ' → CCtxJ T Γ' ξ'
    l' → Prop
  /-- the hole -/
  | hole {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      : CCtxDer Sg 𝓔 Ax R L' P' (.reg L' (.hole (ξ' := ξ')) P')
  -- the rules that are not about the terms (equations.md 4.3)
  | conseq {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
      {P P₂ : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → P₂.Entails P →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P₂)
  | narrowReg {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L₂ : LTyR T.parts Γ l}
      {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → SubD L₂ L →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | or {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
      {P P₂ : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P₂) → CCtxDer Sg 𝓔 Ax R L' P' (.reg L C (P.or P₂))
  | bot {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C .bot)
  | frameReg {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → (F : CAssn T Γ) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg (L.star F) C (P.star F))
  | effReg {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L₂ : LTyR T.parts Γ l}
      {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) →
      L.set Fx.none = L₂.set Fx.none → CCtxDer Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | subLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → SubD M M₂ →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M₂)
  | narrowLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L L₂ : LTyR T.parts Γ l}
      {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → SubD L₂ L → CCtxDer Sg 𝓔 Ax R L' P' (.lab L₂ C M)
  | frameLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)}
      {M : LTyR T.parts Γ k} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → (F : CAssn T Γ) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab (L.star F) C (M.star F))
  | effLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L L₂ : LTyR T.parts Γ l}
      {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) →
      L.set Fx.none = L₂.set Fx.none → M.set Fx.none = M₂.set Fx.none →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L₂ C M₂)
  /-- intersection of label types -/
  | meet {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M₂) → CCtxDer Sg 𝓔 Ax R L' P' (.lab L C (M.meet M₂))
  /-- `∃` for a label type: as `ex` -/
  | exLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)} {M : LTyR T.parts (A :: Γ) k} :
      CCtxDer Sg 𝓔 Ax R (L'.ren (C.renHole (MRen.wkG (A := A))).all)
          (P'.ren (C.renHole MRen.wkG).all)
        (.lab L.wk (C.ren MRen.wkG) M) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M.ex)
  /-- `∃`: the context is weakened by the variable, and the type of its hole with it -/
  | ex {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssn T (A :: Γ)} :
      CCtxDer Sg 𝓔 Ax R (L'.ren (C.renHole (MRen.wkG (A := A))).all)
          (P'.ren (C.renHole MRen.wkG).all)
        (.reg L.wk (C.ren MRen.wkG) P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P.ex)
  -- the frames (equations.md 4.4)
  | fst {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab (.prod k k₂))} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.fst C) M₁)
  | snd {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab (.prod k k₂))} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.snd C) M₂)
  | pairL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)} {s : CTm T Γ ξ l (.lab k₂)} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M₁) → CDerOn Sg 𝓔 Ax R (.lab .part L s M₂) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.pairL C s) (.prod M₁ M₂))
  | pairR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {t : CTm T Γ ξ l (.lab k)} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k₂)} :
      CDerOn Sg 𝓔 Ax R (.lab .part L t M₁) → CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M₂) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.pairR t C) (.prod M₁ M₂))
  | lam {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {C : CCtx T Γ' ξ' l' (A :: Γ) ξ.c l .reg} (φ : Fx) : CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.lam C) (.arr A P φ))
  | fixL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k₂} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)}
      {t : CTm T Γ ξ (.prod k k₂) (.lab k₂)} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C K) →
      CDerOn Sg 𝓔 Ax R (.lab .part (.prod K M) t M) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.fixL C t) M)
  | fixR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k₂} {s : CTm T Γ ξ l (.lab k)}
      {C : CCtx T Γ' ξ' l' Γ ξ (.prod k k₂) (.lab k₂)} : CDerOn Sg 𝓔 Ax R (.lab .part L s K) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab (.prod K M) C M) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.fixR s C) M)
  | sletLabL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k₂} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab k₂)} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOn Sg 𝓔 Ax R (.lab .part M s K) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.sletL C s) K)
  | sletLabR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k₂} {t : CTm T Γ ξ l (.lab k)} {C : CCtx T Γ' ξ' l' Γ ξ k (.lab k₂)} :
      CDerOn Sg 𝓔 Ax R (.lab .part L t M) → CCtxDer Sg 𝓔 Ax R L' P' (.lab M C K) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.sletR t C) K)
  | app {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {φ : Fx} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab (.arr A))} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C (.arr A P φ)) → (v : Tm S .pure ξ.ctx A) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.app C v) (P.subst v.lg))
  | let_ {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure ξ.ctx A} {C : CCtx T Γ' ξ' l' (A :: Γ) ξ.c l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.eqTop v.lg))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.let_ v C) P)
  | letpair {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.prod A B)} {C : CCtx T Γ' ξ' l' (B :: A :: Γ) ξ.c.c l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk.wk C (P.wk.wk.and (Assn.pairTop v.lg))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.letpair v C) P)
  | op {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {C : CCtx T Γ' ξ' l' (S.etrg f :: Γ) ξ.c l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C ((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftA T ((Sg.sp f).preAt v.lg e)).star F))
  | opFresh {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {C : CCtx T Γ' ξ' l' (S.etrg f :: Γ) ξ.c l .reg} : Sg.fresh f →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk).and Assn.fresh)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftA T ((Sg.sp f).preAt v.lg e)).star F))
  | caseL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.sum A B)} {C : CCtx T Γ' ξ' l' (A :: Γ) ξ.c l .reg}
      {r₂ : CTm T (B :: Γ) ξ.c l .reg} {ε : 𝓔.E (B :: Γ)} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.inlTop v.lg))) →
      CDerOn Sg 𝓔 Ax R (.reg .part L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.caseL v C r₂) P)
  | caseR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.sum A B)} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
      {C : CCtx T Γ' ξ' l' (B :: Γ) ξ.c l .reg} {ε : 𝓔.E (A :: Γ)} :
      CDerOn Sg 𝓔 Ax R (.reg .part L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.inrTop v.lg))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.caseR v r₁ C) P)
  | sletRegL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {C : CCtx T Γ' ξ' l' Γ ξ l (.lab k)} {u : CTm T Γ ξ k .reg} {ε : 𝓔.E Γ} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOn Sg 𝓔 Ax R (.reg .part M u P ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.sletL C u) P)
  | sletRegR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {t : CTm T Γ ξ l (.lab k)} {C : CCtx T Γ' ξ' l' Γ ξ k .reg} :
      CDerOn Sg 𝓔 Ax R (.lab .part L t M) → CCtxDer Sg 𝓔 Ax R L' P' (.reg M C P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.sletR t C) P)
  | observe {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {C : CCtx T Γ' ξ' l' (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
      (∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → I.Observable A (P.fam γ)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.observe A P C) ((liftA T (P.subst e)).star F))
  -- the frames of threads and locks (equations.md 4.12)
  | forkL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ}
      {F Φ : CAssn T Γ}
      {φ : Fx} {C : CCtx T Γ' ξ' l' Γ ξ (.arr .unit) .reg}
      {r₂ : CTm T (.base T.tid :: Γ) ξ.c l .reg}
      {ε : 𝓔.E (.base T.tid :: Γ)} :
      Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) C
          (((obsA T Γ Q.lv ∅).star P.assn).and Φ)) →
      CDerOn Sg 𝓔 Ax R (.reg .part L.wk r₂ ((handle (.var .z) Q.wk).star F.wk) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.forkL P Q C r₂) (P.assn.star F))
  | forkR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ}
      {F Φ : CAssn T Γ}
      {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg} {C : CCtx T Γ' ξ' l' (.base T.tid :: Γ) ξ.c l .reg}
      {ε : 𝓔.E Γ} : Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      CDerOn Sg 𝓔 Ax R
        (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
          (((obsA T Γ Q.lv ∅).star P.assn).and Φ) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C ((handle (.var .z) Q.wk).star F.wk)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.forkR P Q c C) (P.assn.star F))
  | join {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C (Q.assn.star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.join v C) ((handle v.lg Q).star F))
  | detach {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → CCtxDer Sg 𝓔 Ax R L' P' (.reg L C F) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.detach v C) ((handle v.lg Q).star F))
  | newlock {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {C : CCtx T Γ' ξ' l' (.base T.lck :: Γ) ξ.c l .reg} :
      (∀ γ, ((R₀.assn.star F).sat γ).Nonempty → Precise T.sem (R₀.at γ)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L.wk C ((lockA 1 one_pos (le_refl 1) (.var .z) R₀.wk).star F.wk)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.newlock R₀ C) (R₀.assn.star F))
  | acquire {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C ((((obsA T Γ m (insert R₀.lv O)).star R₀.assn).star
        (heldA x hx hx' v.lg R₀)).star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.acquire v C)
        (((obsA T Γ m O).star (lockA x hx hx' v.lg R₀)).star F))
  | release {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L C (((obsA T Γ m (O.erase R₀.lv)).star (lockA x hx hx' v.lg R₀)).star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.release v C)
        ((((obsA T Γ m O).star R₀.assn).star (heldA x hx hx' v.lg R₀)).star F))
  | destroy {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C (R₀.assn.star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.destroy v C)
        ((lockA 1 one_pos (le_refl 1) v.lg R₀).star F))

end Ref

end SSA.Designated
