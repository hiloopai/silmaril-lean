module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxTy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The forms of judgement for a context whose hole is at `Γ'` and `l'`. -/
inductive CCtxJD16 (T : ThrModelD16 I) (Γ' : Ctx S) (l' : S.LTy) : Type
  /-- `Γ | k : L ⊢ C[−] : P` -/
  | reg {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (C : CCtxD16 T Γ' l' Γ l .reg) (P : CAssnD16 T Γ)
  /-- `Γ | k : L ⊢ C[−] : M` -/
  | lab {Γ : Ctx S} {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (C : CCtxD16 T Γ' l' Γ l (.lab k))
      (M : LTyRD16 T.parts Γ k)

variable {T : ThrModelD16 I} {Γ' : Ctx S} {l' : S.LTy}

/-- The equation between `C[r]` and `C[r']`, at the type of the context. -/
@[reducible] def CCtxJD16.eq (r r' : CTmD16 T Γ' l' .reg) : CCtxJD16 T Γ' l' → CEqJD16 T
  | .reg L C P => .reg L (C.plug r) (C.plug r') P
  | .lab L C M => .lab L (C.plug r) (C.plug r') M

/-- **The typing of a context.**  `CCtxDer Sg 𝓔 Ax R L' P' J`: the context of `J` has the type of
`J` when its hole is `Γ' | k' : L' ⊢ − : P'`.  A subterm without the hole is typed with the rules in
`R`, in the partial mode. -/
inductive CCtxDerD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) :
    {Γ' : Ctx S} → {l' : S.LTy} → LTyRD16 T.parts Γ' l' → CAssnD16 T Γ' → CCtxJD16 T Γ' l' → Prop
  /-- the hole -/
  | hole {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L' .hole P')
  -- the rules that are not about the terms (equations.md 4.3)
  | conseq {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l .reg}
      {P P₂ : CAssnD16 T Γ} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P) → P₂.Entails P →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P₂)
  | narrowReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L L₂ : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l .reg}
      {P : CAssnD16 T Γ} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P) → SubDD16 L₂ L →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | or {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l .reg}
      {P P₂ : CAssnD16 T Γ} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P₂) → CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C (P.or P₂))
  | bot {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l .reg} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C .bot)
  | frameReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l .reg}
      {P : CAssnD16 T Γ} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P) → (F : CAssnD16 T Γ) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg (L.star F) C (P.star F))
  | effReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L L₂ : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l .reg}
      {P : CAssnD16 T Γ} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P) →
      L.set Fx.none = L₂.set Fx.none → CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | subLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyRD16 T.parts Γ k} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M) → SubDD16 M M₂ →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M₂)
  | narrowLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L L₂ : LTyRD16 T.parts Γ l}
      {C : CCtxD16 T Γ' l' Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M) → SubDD16 L₂ L → CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L₂ C M)
  | frameLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l (.lab k)}
      {M : LTyRD16 T.parts Γ k} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M) → (F : CAssnD16 T Γ) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab (L.star F) C (M.star F))
  | effLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L L₂ : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyRD16 T.parts Γ k} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M) →
      L.set Fx.none = L₂.set Fx.none → M.set Fx.none = M₂.set Fx.none →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L₂ C M₂)
  /-- intersection of label types -/
  | meet {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyRD16 T.parts Γ k} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M₂) → CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C (M.meet M₂))
  /-- `∃` for a label type: as `ex` -/
  | exLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {C : CCtxD16 T Γ' l' Γ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k} :
      CCtxDerD16 Sg 𝓔 Ax R (L'.ren (C.renHole (Ren.wk (A := A)))) (P'.ren (C.renHole Ren.wk))
        (.lab L.wk (C.ren Ren.wk) M) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M.ex)
  /-- `∃`: the context is weakened by the variable, and the type of its hole with it -/
  | ex {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {C : CCtxD16 T Γ' l' Γ l .reg}
      {P : CAssnD16 T (A :: Γ)} :
      CCtxDerD16 Sg 𝓔 Ax R (L'.ren (C.renHole (Ren.wk (A := A)))) (P'.ren (C.renHole Ren.wk))
        (.reg L.wk (C.ren Ren.wk) P) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P.ex)
  -- the frames (equations.md 4.4)
  | fst {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {C : CCtxD16 T Γ' l' Γ l (.lab (.prod k k₂))} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.fst C) M₁)
  | snd {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {C : CCtxD16 T Γ' l' Γ l (.lab (.prod k k₂))} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.snd C) M₂)
  | pairL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {C : CCtxD16 T Γ' l' Γ l (.lab k)} {s : CTmD16 T Γ l (.lab k₂)} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M₁) → CDerOnD16 Sg 𝓔 Ax R (.lab .part L s M₂) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.pairL C s) (.prod M₁ M₂))
  | pairR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {t : CTmD16 T Γ l (.lab k)} {C : CCtxD16 T Γ' l' Γ l (.lab k₂)} :
      CDerOnD16 Sg 𝓔 Ax R (.lab .part L t M₁) → CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M₂) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.pairR t C) (.prod M₁ M₂))
  | lam {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T (A :: Γ)}
      {C : CCtxD16 T Γ' l' (A :: Γ) l .reg} (φ : Fx) : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L.wk C P) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.lam C) (.arr A P φ))
  | fixL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k}
      {M : LTyRD16 T.parts Γ k₂} {C : CCtxD16 T Γ' l' Γ l (.lab k)}
      {t : CTmD16 T Γ (.prod k k₂) (.lab k₂)} : CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C K) →
      CDerOnD16 Sg 𝓔 Ax R (.lab .part (.prod K M) t M) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.fixL C t) M)
  | fixR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k}
      {M : LTyRD16 T.parts Γ k₂} {s : CTmD16 T Γ l (.lab k)}
      {C : CCtxD16 T Γ' l' Γ (.prod k k₂) (.lab k₂)} : CDerOnD16 Sg 𝓔 Ax R (.lab .part L s K) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab (.prod K M) C M) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.fixR s C) M)
  | sletLabL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {K : LTyRD16 T.parts Γ k₂} {C : CCtxD16 T Γ' l' Γ l (.lab k)} {s : CTmD16 T Γ k (.lab k₂)} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOnD16 Sg 𝓔 Ax R (.lab .part M s K) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.sletL C s) K)
  | sletLabR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {K : LTyRD16 T.parts Γ k₂} {t : CTmD16 T Γ l (.lab k)} {C : CCtxD16 T Γ' l' Γ k (.lab k₂)} :
      CDerOnD16 Sg 𝓔 Ax R (.lab .part L t M) → CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab M C K) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L (.sletR t C) K)
  | app {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T (A :: Γ)}
      {φ : Fx} {C : CCtxD16 T Γ' l' Γ l (.lab (.arr A))} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C (.arr A P φ)) → (v : Tm S .pure Γ A) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.app C v) (P.subst v))
  | let_ {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure Γ A} {C : CCtxD16 T Γ' l' (A :: Γ) l .reg} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (AssnD16.eqTop v))) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.let_ v C) P)
  | letpair {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.prod A B)} {C : CCtxD16 T Γ' l' (B :: A :: Γ) l .reg} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L.wk.wk C (P.wk.wk.and (AssnD16.pairTop v))) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.letpair v C) P)
  | op {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ}
      {C : CCtxD16 T Γ' l' (S.etrg f :: Γ) l .reg} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L.wk C ((liftAD16 T ((Sg.sp f).postAt v e)).star F.wk)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftAD16 T ((Sg.sp f).preAt v e)).star F))
  | opFresh {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ}
      {C : CCtxD16 T Γ' l' (S.etrg f :: Γ) l .reg} : Sg.fresh f →
      CCtxDerD16 Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftAD16 T ((Sg.sp f).postAt v e)).star F.wk).and AssnD16.fresh)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftAD16 T ((Sg.sp f).preAt v e)).star F))
  | caseL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.sum A B)} {C : CCtxD16 T Γ' l' (A :: Γ) l .reg}
      {r₂ : CTmD16 T (B :: Γ) l .reg} {ε : 𝓔.E (B :: Γ)} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (AssnD16.inlTop v))) →
      CDerOnD16 Sg 𝓔 Ax R (.reg .part L.wk r₂ (P.wk.and (AssnD16.inrTop v)) ε) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.caseL v C r₂) P)
  | caseR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.sum A B)} {r₁ : CTmD16 T (A :: Γ) l .reg}
      {C : CCtxD16 T Γ' l' (B :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)} :
      CDerOnD16 Sg 𝓔 Ax R (.reg .part L.wk r₁ (P.wk.and (AssnD16.inlTop v)) ε) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (AssnD16.inrTop v))) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.caseR v r₁ C) P)
  | sletRegL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {P : CAssnD16 T Γ} {C : CCtxD16 T Γ' l' Γ l (.lab k)} {u : CTmD16 T Γ k .reg} {ε : 𝓔.E Γ} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOnD16 Sg 𝓔 Ax R (.reg .part M u P ε) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.sletL C u) P)
  | sletRegR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {P : CAssnD16 T Γ} {t : CTmD16 T Γ l (.lab k)} {C : CCtxD16 T Γ' l' Γ k .reg} :
      CDerOnD16 Sg 𝓔 Ax R (.lab .part L t M) → CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg M C P) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.sletR t C) P)
  | observe {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
      {F : CAssnD16 T Γ} {C : CCtxD16 T Γ' l' (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
      CCtxDerD16 Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.observe A P C) ((liftAD16 T (P.subst e)).star F))
  -- the frames of threads and locks (equations.md 4.12)
  | forkL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P Q : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ}
      {φ : Fx} {C : CCtxD16 T Γ' l' Γ (.arr .unit) .reg} {r₂ : CTmD16 T (.base T.tid :: Γ) l .reg}
      {ε : 𝓔.E (.base T.tid :: Γ)} :
      Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P'
        (.reg (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) C
          (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ)) →
      CDerOnD16 Sg 𝓔 Ax R (.reg .part L.wk r₂ ((handleD16 (.var .z) Q.wk).star F.wk) ε) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.forkL P Q C r₂) (P.assn.star F))
  | forkR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P Q : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ}
      {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg} {C : CCtxD16 T Γ' l' (.base T.tid :: Γ) l .reg}
      {ε : 𝓔.E Γ} : Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      CDerOnD16 Sg 𝓔 Ax R
        (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
          (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) ε) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L.wk C ((handleD16 (.var .z) Q.wk).star F.wk)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.forkR P Q c C) (P.assn.star F))
  | join {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {C : CCtxD16 T Γ' l' Γ l .reg} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C (Q.assn.star F)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.join v C) ((handleD16 v Q).star F))
  | detach {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {C : CCtxD16 T Γ' l' Γ l .reg} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C F) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.detach v C) ((handleD16 v Q).star F))
  | newlock {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {C : CCtxD16 T Γ' l' (.base T.lck :: Γ) l .reg} :
      (∀ γ, ((R₀.assn.star F).sat γ).Nonempty → Precise T.sem (R₀.at γ)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P'
        (.reg L.wk C ((lockAD16 1 one_pos (le_refl 1) (.var .z) R₀.wk).star F.wk)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.newlock R₀ C) (R₀.assn.star F))
  | acquire {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtxD16 T Γ' l' Γ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C ((((obsAD16 T Γ m (insert R₀.lv O)).star R₀.assn).star
        (heldAD16 x hx hx' v R₀)).star F)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.acquire v C)
        (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v R₀)).star F))
  | release {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtxD16 T Γ' l' Γ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDerD16 Sg 𝓔 Ax R L' P'
        (.reg L C (((obsAD16 T Γ m (O.erase R₀.lv)).star (lockAD16 x hx hx' v R₀)).star F)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.release v C)
        ((((obsAD16 T Γ m O).star R₀.assn).star (heldAD16 x hx hx' v R₀)).star F))
  | destroy {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtxD16 T Γ' l' Γ l .reg} :
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C (R₀.assn.star F)) →
      CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L (.destroy v C)
        ((lockAD16 1 one_pos (le_refl 1) v R₀).star F))

end Ref

end SSA
