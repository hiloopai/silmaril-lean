module

public import Silmaril.SSA.Krishnaswami.Conc.CtxRen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxTy.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The typing of a one-hole context, and congruence (notes/concurrent/equations.md 4.4)

The typing of a context is the typing of an equation with the two sides left out: a context is
typed by the rules that an equation between `C[r]` and `C[r']` is derived by, given one of `r` and
`r'`.  So the rules are the congruence rules of `CDer` (`Conc/Rules.lean`), one for each place of a
subterm in each former, and the rules of equality that are not about the terms.  The subterms
of a frame that do not have the hole are typed by `CDer`, in the partial mode: the reflexivity
of equality asks for a typing in the partial mode.

* `CCtxJ T Γ' l'`: the two forms of judgement for a context whose hole is at `Γ'` and `l'`:
  `Γ | k : L ⊢ C[−] : P` and `Γ | k : L ⊢ C[−] : M`.  `CCtxJ.eq J r r'`: the equation between `C[r]` and
  `C[r']` at the type of `J`.
* `CCtxDer Sg 𝓔 Ax R L' P' J`: the context of `J` has the type of `J`, when the hole is
  `Γ' | k' : L' ⊢ − : P'`.  The other subterms are typed with the rules in `R`.
* `CCtxDer.cong`: **congruence**.  From an equation between `r` and `r'` at the type of the hole and
  the typing of the context, the equation between `C[r]` and `C[r']`.  It is derived with the rules
  of equality and the rules that type the other subterms, where the laws are closed under
  substitution.  `CCtxDer.cong_cDer`: for all the rules.
* `CCtxDer.mono`: more rules type more contexts.

Every former of `CTm` with a subterm has a congruence rule for each of its subterms, so there is
a rule here for each frame of `CCtx`.

The rule of `∃` (`ex`) weakens the context by the variable, and the type of its hole with it:
the hole is under the binders of the context, so its type is renamed by the weakening under them
(`CCtx.renHole`).  So the type of the hole is an index of `CCtxDer`, and congruence weakens the
equation at the hole, by (S2).

What is not here: intersection of label types, which has no rule of equality in `CDer`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The forms of judgement for a context whose hole is at `Γ'` and `l'`. -/
inductive CCtxJ (T : ThrModel I) (Γ' : Ctx S) (l' : S.LTy) : Type
  /-- `Γ | k : L ⊢ C[−] : P` -/
  | reg {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) (C : CCtx T Γ' l' Γ l .reg) (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ C[−] : M` -/
  | lab {Γ : Ctx S} {l k : S.LTy} (L : LTyR T.parts Γ l) (C : CCtx T Γ' l' Γ l (.lab k))
      (M : LTyR T.parts Γ k)

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

/-- The equation between `C[r]` and `C[r']`, at the type of the context. -/
@[reducible] def CCtxJ.eq (r r' : CTm T Γ' l' .reg) : CCtxJ T Γ' l' → CEqJ T
  | .reg L C P => .reg L (C.plug r) (C.plug r') P
  | .lab L C M => .lab L (C.plug r) (C.plug r') M

/-- **The typing of a context.**  `CCtxDer Sg 𝓔 Ax R L' P' J`: the context of `J` has the type of
`J` when its hole is `Γ' | k' : L' ⊢ − : P'`.  A subterm without the hole is typed with the rules in
`R`, in the partial mode. -/
inductive CCtxDer (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop) :
    {Γ' : Ctx S} → {l' : S.LTy} → LTyR T.parts Γ' l' → CAssn T Γ' → CCtxJ T Γ' l' → Prop
  /-- the hole -/
  | hole {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      : CCtxDer Sg 𝓔 Ax R L' P' (.reg L' .hole P')
  -- the rules that are not about the terms (equations.md 4.3)
  | conseq {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P P₂ : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → P₂.Entails P →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P₂)
  | narrowReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L L₂ : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → SubD L₂ L →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | or {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P P₂ : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P₂) → CCtxDer Sg 𝓔 Ax R L' P' (.reg L C (P.or P₂))
  | bot {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C .bot)
  | frameReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → (F : CAssn T Γ) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg (L.star F) C (P.star F))
  | effReg {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L L₂ : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T Γ} : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) →
      L.set Fx.none = L₂.set Fx.none → CCtxDer Sg 𝓔 Ax R L' P' (.reg L₂ C P)
  | subLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → SubD M M₂ →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M₂)
  | narrowLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L L₂ : LTyR T.parts Γ l}
      {C : CCtx T Γ' l' Γ l (.lab k)} {M : LTyR T.parts Γ k} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → SubD L₂ L → CCtxDer Sg 𝓔 Ax R L' P' (.lab L₂ C M)
  | frameLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → (F : CAssn T Γ) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab (L.star F) C (M.star F))
  | effLab {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L L₂ : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l (.lab k)}
      {M M₂ : LTyR T.parts Γ k} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) →
      L.set Fx.none = L₂.set Fx.none → M.set Fx.none = M₂.set Fx.none →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L₂ C M₂)
  /-- `∃`: the context is weakened by the variable, and the type of its hole with it -/
  | ex {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {C : CCtx T Γ' l' Γ l .reg}
      {P : CAssn T (A :: Γ)} :
      CCtxDer Sg 𝓔 Ax R (L'.ren (C.renHole (Ren.wk (A := A)))) (P'.ren (C.renHole Ren.wk))
        (.reg L.wk (C.ren Ren.wk) P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P.ex)
  -- the frames (equations.md 4.4)
  | fst {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab (.prod k k₂))} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.fst C) M₁)
  | snd {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab (.prod k k₂))} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C (.prod M₁ M₂)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.snd C) M₂)
  | pairL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab k)} {s : CTm T Γ l (.lab k₂)} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M₁) → CDerOn Sg 𝓔 Ax R (.lab .part L s M₂) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.pairL C s) (.prod M₁ M₂))
  | pairR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k₂} {t : CTm T Γ l (.lab k)} {C : CCtx T Γ' l' Γ l (.lab k₂)} :
      CDerOn Sg 𝓔 Ax R (.lab .part L t M₁) → CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M₂) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.pairR t C) (.prod M₁ M₂))
  | lam {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {C : CCtx T Γ' l' (A :: Γ) l .reg} (φ : Fx) : CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.lam C) (.arr A P φ))
  | fixL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab k)}
      {t : CTm T Γ (.prod k k₂) (.lab k₂)} : CCtxDer Sg 𝓔 Ax R L' P' (.lab L C K) →
      CDerOn Sg 𝓔 Ax R (.lab .part (.prod K M) t M) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.fixL C t) M)
  | fixR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k₂} {s : CTm T Γ l (.lab k)}
      {C : CCtx T Γ' l' Γ (.prod k k₂) (.lab k₂)} : CDerOn Sg 𝓔 Ax R (.lab .part L s K) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab (.prod K M) C M) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.fixR s C) M)
  | sletLabL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k₂} {C : CCtx T Γ' l' Γ l (.lab k)} {s : CTm T Γ k (.lab k₂)} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOn Sg 𝓔 Ax R (.lab .part M s K) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.sletL C s) K)
  | sletLabR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k k₂ : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k₂} {t : CTm T Γ l (.lab k)} {C : CCtx T Γ' l' Γ k (.lab k₂)} :
      CDerOn Sg 𝓔 Ax R (.lab .part L t M) → CCtxDer Sg 𝓔 Ax R L' P' (.lab M C K) →
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L (.sletR t C) K)
  | app {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {φ : Fx} {C : CCtx T Γ' l' Γ l (.lab (.arr A))} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C (.arr A P φ)) → (v : Tm S .pure Γ A) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.app C v) (P.subst v))
  | let_ {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ A} {C : CCtx T Γ' l' (A :: Γ) l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.eqTop v))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.let_ v C) P)
  | letpair {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.prod A B)} {C : CCtx T Γ' l' (B :: A :: Γ) l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk.wk C (P.wk.wk.and (Assn.pairTop v))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.letpair v C) P)
  | op {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {C : CCtx T Γ' l' (S.etrg f :: Γ) l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C ((liftA T ((Sg.sp f).postAt v e)).star F.wk)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftA T ((Sg.sp f).preAt v e)).star F))
  | opFresh {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {C : CCtx T Γ' l' (S.etrg f :: Γ) l .reg} : Sg.fresh f →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftA T ((Sg.sp f).postAt v e)).star F.wk).and Assn.fresh)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L (.op f v C) ((liftA T ((Sg.sp f).preAt v e)).star F))
  | caseL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.sum A B)} {C : CCtx T Γ' l' (A :: Γ) l .reg}
      {r₂ : CTm T (B :: Γ) l .reg} {ε : 𝓔.E (B :: Γ)} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.inlTop v))) →
      CDerOn Sg 𝓔 Ax R (.reg .part L.wk r₂ (P.wk.and (Assn.inrTop v)) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.caseL v C r₂) P)
  | caseR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.sum A B)} {r₁ : CTm T (A :: Γ) l .reg}
      {C : CCtx T Γ' l' (B :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)} :
      CDerOn Sg 𝓔 Ax R (.reg .part L.wk r₁ (P.wk.and (Assn.inlTop v)) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and (Assn.inrTop v))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.caseR v r₁ C) P)
  | sletRegL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {C : CCtx T Γ' l' Γ l (.lab k)} {u : CTm T Γ k .reg} {ε : 𝓔.E Γ} :
      CCtxDer Sg 𝓔 Ax R L' P' (.lab L C M) → CDerOn Sg 𝓔 Ax R (.reg .part M u P ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.sletL C u) P)
  | sletRegR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {C : CCtx T Γ' l' Γ k .reg} :
      CDerOn Sg 𝓔 Ax R (.lab .part L t M) → CCtxDer Sg 𝓔 Ax R L' P' (.reg M C P) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.sletR t C) P)
  -- the frames of ghost code and of `new` (equations.md 4.8)
  | inhale {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {C : CCtx T Γ' l' (A :: Γ) l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C ((liftA T P).star F.wk)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.inhale A P C) F)
  | exhale {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {C : CCtx T Γ' l' (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (F.wk.and (Assn.eqTop e))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.exhale A P C) ((liftA T (P.subst e)).star F))
  | observe {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {C : CCtx T Γ' l' (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Functional) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L.wk C (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.observe A P C) ((liftA T (P.subst e)).star F))
  | new {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {C : CCtx T Γ' l' (.base I.loc :: Γ) l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C (P.wk.and Assn.fresh)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.new C) P)
  -- the frames of threads and locks (equations.md 4.12)
  | forkL {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {C : CCtx T Γ' l' Γ (.arr .unit) .reg} {r₂ : CTm T (.base T.tid :: Γ) l .reg}
      {ε : 𝓔.E (.base T.tid :: Γ)} : (∀ γ, Precise T.sem (P.at γ)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) C
          ((obsA T Γ Q.lv ∅).star P.assn)) →
      CDerOn Sg 𝓔 Ax R (.reg .part L.wk r₂ ((handle (.var .z) Q.wk).star F.wk) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.forkL P Q C r₂) (P.assn.star F))
  | forkR {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {c : CTm T Γ (.arr .unit) .reg} {C : CCtx T Γ' l' (.base T.tid :: Γ) l .reg}
      {ε : 𝓔.E Γ} : (∀ γ, Precise T.sem (P.at γ)) →
      CDerOn Sg 𝓔 Ax R
        (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
          ((obsA T Γ Q.lv ∅).star P.assn) ε) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L.wk C ((handle (.var .z) Q.wk).star F.wk)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.forkR P Q c C) (P.assn.star F))
  | join {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {C : CCtx T Γ' l' Γ l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C (Q.assn.star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.join v C) ((handle v Q).star F))
  | detach {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {C : CCtx T Γ' l' Γ l .reg} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → CCtxDer Sg 𝓔 Ax R L' P' (.reg L C F) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.detach v C) ((handle v Q).star F))
  | newlock {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {C : CCtx T Γ' l' (.base T.lck :: Γ) l .reg} : (∀ γ, Precise T.sem (R₀.at γ)) →
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L.wk C ((lockA 1 one_pos (le_refl 1) (.var .z) R₀.wk).star F.wk)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.newlock R₀ C) (R₀.assn.star F))
  | acquire {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtx T Γ' l' Γ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C ((((obsA T Γ m (insert R₀.lv O)).star R₀.assn).star
        (heldA x hx hx' v R₀)).star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.acquire v C)
        (((obsA T Γ m O).star (lockA x hx hx' v R₀)).star F))
  | release {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtx T Γ' l' Γ l .reg} {m : WithTop ℕ}
      {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CCtxDer Sg 𝓔 Ax R L' P'
        (.reg L C (((obsA T Γ m (O.erase R₀.lv)).star (lockA x hx hx' v R₀)).star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.release v C)
        ((((obsA T Γ m O).star R₀.assn).star (heldA x hx hx' v R₀)).star F))
  | destroy {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R₀ : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {C : CCtx T Γ' l' Γ l .reg} :
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L C (R₀.assn.star F)) →
      CCtxDer Sg 𝓔 Ax R L' P' (.reg L (.destroy v C)
        ((lockA 1 one_pos (le_refl 1) v R₀).star F))

end Ref

end SSA
