module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.CtxRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRules.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxTy.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The forms of judgement for a context whose hole is at `Γ'` and `l'`. -/
inductive CCtxJ9BA (T : ThrModelD16 I) (Γ' : Ctx S) (ξ' : Comp Γ') (l' : S.LTy) : Type
  /-- `Γ | k : L ⊢ C[−] : P` -/
  | reg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg)
      (P : CAssnD16 T Γ)
  /-- `Γ | k : L ⊢ C[−] : M` -/
  | lab {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyRD16 T.parts Γ l)
      (C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k))
      (M : LTyRD16 T.parts Γ k)

variable {T : ThrModelD16 I} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- The equation between `C[r]` and `C[r']`, at the type of the context. -/
@[reducible] def CCtxJ9BA.eq (r r' : CTm9BA T Γ' ξ' l' .reg) : CCtxJ9BA T Γ' ξ' l' → CEqJ9BA T
  | .reg L C P => .reg L (C.plug r) (C.plug r') P
  | .lab L C M => .lab L (C.plug r) (C.plug r') M

/-- **The typing of a context.**  `CCtxDer Sg 𝓔 Ax R L' P' J`: the context of `J` has the type of
`J` when its hole is `Γ' | k' : L' ⊢ − : P'`.  A subterm without the hole is typed with the rules in
`R`, in the partial mode. -/
inductive CCtxDer9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) :
    {Γ' : Ctx S} → {ξ' : Comp Γ'} → {l' : S.LTy} → LTyRD16 T.parts Γ' l' → CAssnD16 T Γ' → CCtxJ9BA T Γ' ξ'
    l' → Prop
  /-- the hole -/
  | hole {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L' (.hole (ξ' := ξ')) P')
  -- the rules that are not about the terms (equations.md 4.3)
  | conseq {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
      {P P₂ : CAssnD16 T Γ} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P) → P₂.Entails P →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P₂)
  | narrowReg {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L₂ : LTyRD16 T.parts Γ l}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssnD16 T Γ} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P) → SubDD16 L₂ L →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | or {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
      {P P₂ : CAssnD16 T Γ} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P₂) → CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C (P.or P₂))
  | bot {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C .bot)
  | frameReg {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssnD16 T Γ} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P) → (F : CAssnD16 T Γ) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg (L.star F) C (P.star F))
  | effReg {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L₂ : LTyRD16 T.parts Γ l}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssnD16 T Γ} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P) →
      L.set Fx.none = L₂.set Fx.none → CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | subLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)}
      {M M₂ : LTyRD16 T.parts Γ k} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M) → SubDD16 M M₂ →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M₂)
  | narrowLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L L₂ : LTyRD16 T.parts Γ l}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M) → SubDD16 L₂ L → CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L₂ C M)
  | frameLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)}
      {M : LTyRD16 T.parts Γ k} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M) → (F : CAssnD16 T Γ) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab (L.star F) C (M.star F))
  | effLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L L₂ : LTyRD16 T.parts Γ l}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)}
      {M M₂ : LTyRD16 T.parts Γ k} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M) →
      L.set Fx.none = L₂.set Fx.none → M.set Fx.none = M₂.set Fx.none →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L₂ C M₂)
  /-- intersection of label types -/
  | meet {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)}
      {M M₂ : LTyRD16 T.parts Γ k} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M₂) → CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C (M.meet M₂))
  /-- `∃` for a label type: as `ex` -/
  | exLab {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k} :
      CCtxDer9BA Sg 𝓔 Ax R (L'.ren (C.renHole (MRen.wkG (A := A))).all)
          (P'.ren (C.renHole MRen.wkG).all)
        (.lab L.wk (C.ren MRen.wkG) M) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M.ex)
  /-- `∃`: the context is weakened by the variable, and the type of its hole with it -/
  | ex {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
      {P : CAssnD16 T (A :: Γ)} :
      CCtxDer9BA Sg 𝓔 Ax R (L'.ren (C.renHole (MRen.wkG (A := A))).all)
          (P'.ren (C.renHole MRen.wkG).all)
        (.reg L.wk (C.ren MRen.wkG) P) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P.ex)
  -- the frames (equations.md 4.4)
  | fst {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab (.prod k k₂))} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.fst C) M₁)
  | snd {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab (.prod k k₂))} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.snd C) M₂)
  | pairL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ l (.lab k₂)} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M₁) → CDerOn9BA Sg 𝓔 Ax R (.lab .part L s M₂) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.pairL C s) (.prod M₁ M₂))
  | pairR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k₂} {t : CTm9BA T Γ ξ l (.lab k)} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k₂)} :
      CDerOn9BA Sg 𝓔 Ax R (.lab .part L t M₁) → CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M₂) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.pairR t C) (.prod M₁ M₂))
  | lam {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T (A :: Γ)}
      {C : CCtx9BA T Γ' ξ' l' (A :: Γ) ξ.c l .reg} (φ : Fx) : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L.wk C P) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.lam C) (.arr A P φ))
  | fixL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k}
      {M : LTyRD16 T.parts Γ k₂} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)}
      {t : CTm9BA T Γ ξ (.prod k k₂) (.lab k₂)} : CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C K) →
      CDerOn9BA Sg 𝓔 Ax R (.lab .part (.prod K M) t M) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.fixL C t) M)
  | fixR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k}
      {M : LTyRD16 T.parts Γ k₂} {s : CTm9BA T Γ ξ l (.lab k)}
      {C : CCtx9BA T Γ' ξ' l' Γ ξ (.prod k k₂) (.lab k₂)} : CDerOn9BA Sg 𝓔 Ax R (.lab .part L s K) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab (.prod K M) C M) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.fixR s C) M)
  | sletLabL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {K : LTyRD16 T.parts Γ k₂} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ k (.lab k₂)} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOn9BA Sg 𝓔 Ax R (.lab .part M s K) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.sletL C s) K)
  | sletLabR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k k₂ : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {K : LTyRD16 T.parts Γ k₂} {t : CTm9BA T Γ ξ l (.lab k)} {C : CCtx9BA T Γ' ξ' l' Γ ξ k (.lab k₂)} :
      CDerOn9BA Sg 𝓔 Ax R (.lab .part L t M) → CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab M C K) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L (.sletR t C) K)
  | app {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T (A :: Γ)}
      {φ : Fx} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab (.arr A))} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C (.arr A P φ)) → (v : Tm S .pure ξ.ctx A) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.app C v) (P.subst v.lg))
  | let_ {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx A} {C : CCtx9BA T Γ' ξ' l' (A :: Γ) ξ.c l .reg} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (AssnD16.eqTop v.lg))) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.let_ v C) P)
  | letpair {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.prod A B)} {C : CCtx9BA T Γ' ξ' l' (B :: A :: Γ) ξ.c.c l .reg} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L.wk.wk C (P.wk.wk.and (AssnD16.pairTop v.lg))) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.letpair v C) P)
  | op {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ}
      {C : CCtx9BA T Γ' ξ' l' (S.etrg f :: Γ) ξ.c l .reg} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L.wk C ((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftAD16 T ((Sg.sp f).preAt v.lg e)).star F))
  | opFresh {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ}
      {C : CCtx9BA T Γ' ξ' l' (S.etrg f :: Γ) ξ.c l .reg} : Sg.fresh f →
      CCtxDer9BA Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk).and AssnD16.fresh)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftAD16 T ((Sg.sp f).preAt v.lg e)).star F))
  | caseL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.sum A B)} {C : CCtx9BA T Γ' ξ' l' (A :: Γ) ξ.c l .reg}
      {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg} {ε : 𝓔.E (B :: Γ)} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (AssnD16.inlTop v.lg))) →
      CDerOn9BA Sg 𝓔 Ax R (.reg .part L.wk r₂ (P.wk.and (AssnD16.inrTop v.lg)) ε) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.caseL v C r₂) P)
  | caseR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.sum A B)} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
      {C : CCtx9BA T Γ' ξ' l' (B :: Γ) ξ.c l .reg} {ε : 𝓔.E (A :: Γ)} :
      CDerOn9BA Sg 𝓔 Ax R (.reg .part L.wk r₁ (P.wk.and (AssnD16.inlTop v.lg)) ε) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (AssnD16.inrTop v.lg))) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.caseR v r₁ C) P)
  | sletRegL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {P : CAssnD16 T Γ} {C : CCtx9BA T Γ' ξ' l' Γ ξ l (.lab k)} {u : CTm9BA T Γ ξ k .reg} {ε : 𝓔.E Γ} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOn9BA Sg 𝓔 Ax R (.reg .part M u P ε) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.sletL C u) P)
  | sletRegR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {P : CAssnD16 T Γ} {t : CTm9BA T Γ ξ l (.lab k)} {C : CCtx9BA T Γ' ξ' l' Γ ξ k .reg} :
      CDerOn9BA Sg 𝓔 Ax R (.lab .part L t M) → CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg M C P) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.sletR t C) P)
  | observe {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
      {F : CAssnD16 T Γ} {C : CCtx9BA T Γ' ξ' l' (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
      CCtxDer9BA Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.observe A P C) ((liftAD16 T (P.subst e)).star F))
  -- the frames of threads and locks (equations.md 4.12)
  | forkL {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P Q : FmlInD16 T Γ}
      {F Φ : CAssnD16 T Γ}
      {φ : Fx} {C : CCtx9BA T Γ' ξ' l' Γ ξ (.arr .unit) .reg}
      {r₂ : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
      {ε : 𝓔.E (.base T.tid :: Γ)} :
      Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P'
        (.reg (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) C
          (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ)) →
      CDerOn9BA Sg 𝓔 Ax R (.reg .part L.wk r₂ ((handleD16 (.var .z) Q.wk).star F.wk) ε) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.forkL P Q C r₂) (P.assn.star F))
  | forkR {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P Q : FmlInD16 T Γ}
      {F Φ : CAssnD16 T Γ}
      {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg} {C : CCtx9BA T Γ' ξ' l' (.base T.tid :: Γ) ξ.c l .reg}
      {ε : 𝓔.E Γ} : Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      CDerOn9BA Sg 𝓔 Ax R
        (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
          (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) ε) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L.wk C ((handleD16 (.var .z) Q.wk).star F.wk)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.forkR P Q c C) (P.assn.star F))
  | join {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C (Q.assn.star F)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.join v C) ((handleD16 v.lg Q).star F))
  | detach {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C F) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.detach v C) ((handleD16 v.lg Q).star F))
  | newlock {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {C : CCtx9BA T Γ' ξ' l' (.base T.lck :: Γ) ξ.c l .reg} :
      (∀ γ, ((R₀.assn.star F).sat γ).Nonempty → Precise T.sem (R₀.at γ)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P'
        (.reg L.wk C ((lockAD16 1 one_pos (le_refl 1) (.var .z) R₀.wk).star F.wk)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.newlock R₀ C) (R₀.assn.star F))
  | acquire {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C ((((obsAD16 T Γ m (insert R₀.lv O)).star R₀.assn).star
        (heldAD16 x hx hx' v.lg R₀)).star F)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.acquire v C)
        (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v.lg R₀)).star F))
  | release {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDer9BA Sg 𝓔 Ax R L' P'
        (.reg L C (((obsAD16 T Γ m (O.erase R₀.lv)).star (lockAD16 x hx hx' v.lg R₀)).star F)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.release v C)
        ((((obsAD16 T Γ m O).star R₀.assn).star (heldAD16 x hx hx' v.lg R₀)).star F))
  | destroy {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R₀ : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} :
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C (R₀.assn.star F)) →
      CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L (.destroy v C)
        ((lockAD16 1 one_pos (le_refl 1) v.lg R₀).star F))

end Ref

end SSA
