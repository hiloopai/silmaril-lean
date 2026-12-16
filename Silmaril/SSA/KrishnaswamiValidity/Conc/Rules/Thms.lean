module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Rules.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Rules.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The rules of typing and of equality, one definition. -/
inductive Graded.CDer (Sg : SpecsD16 I) (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) : Graded.CJudg T 𝓔 → Prop
  -- typing (syntax.md §3)
  | stoup (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} :
      Graded.CDer Sg 𝓔 Ax (.lab (ξ := ξ) μ L .stoup L)
  | fst (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k'} {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t (.prod M₁ M₂)) → Graded.CDer Sg 𝓔 Ax (.lab μ L (.fst t) M₁)
  | snd (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k'} {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t (.prod M₁ M₂)) → Graded.CDer Sg 𝓔 Ax (.lab μ L (.snd t) M₂)
  | pair (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k'} {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ l (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M₁) → Graded.CDer Sg 𝓔 Ax (.lab μ L s M₂) →
      Graded.CDer Sg 𝓔 Ax (.lab μ L (.pair t s) (.prod M₁ M₂))
  | top (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} :
      Graded.CDer Sg 𝓔 Ax (.lab (ξ := ξ) μ L .top .top)
  /-- ⇒-intro -/
  | lam (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T (A :: Γ)}
      {r : CTm9BA T (A :: Γ) ξ.c l .reg} {ε : 𝓔.E (A :: Γ)} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r P ε) → Graded.CDer Sg 𝓔 Ax (.lab μ L (.lam r) (.arr A P (𝓔.fx ε)))
  /-- fix: the body is checked against `M` assuming `M`. -/
  | fix {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k}
      {M : LTyRD16 T.parts Γ k'} {s : CTm9BA T Γ ξ l (.lab k)} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L s K) → Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M) t M) →
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.fix s t) M)
  /-- fix↓: the body is checked against `M` at `n` assuming `M` at a smaller `m`. -/
  | fixTotal {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l} {O : S.Ty}
      {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {s : CTm9BA T Γ ξ l (.lab k)}
      {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} (ρ : T.parts.ty O → T.parts.ty O → Prop)
      (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
      WellFounded ρ → Graded.CDer Sg 𝓔 Ax (.lab .tot L s K) →
      Graded.CDer Sg 𝓔 Ax (.lab .tot (.prod K.wk (M.lower ρ hρ)) t.wkG M) →
      Graded.CDer Sg 𝓔 Ax (.lab .tot L (.fix s t) M.ex)
  /-- forget-↓, for a label term -/
  | forgetLab {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k)} : Graded.CDer Sg 𝓔 Ax (.lab .tot L t M) → Graded.CDer Sg 𝓔 Ax (.lab .part L t M)
  | sletLab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {K : LTyRD16 T.parts Γ k'} {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ k (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M) → Graded.CDer Sg 𝓔 Ax (.lab μ M s K) →
      Graded.CDer Sg 𝓔 Ax (.lab μ L (.slet t s) K)
  | subLab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M M' : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k)} : Graded.CDer Sg 𝓔 Ax (.lab μ L t M) → SubDD16 M M' →
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M')
  | narrowLab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L L' : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k)} : Graded.CDer Sg 𝓔 Ax (.lab μ L t M) → SubDD16 L' L →
      Graded.CDer Sg 𝓔 Ax (.lab μ L' t M)
  | meet (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M M' : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M) → Graded.CDer Sg 𝓔 Ax (.lab μ L t M') →
      Graded.CDer Sg 𝓔 Ax (.lab μ L t (M.meet M'))
  | frameLab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M) → (F : CAssnD16 T Γ) → Graded.CDer Sg 𝓔 Ax (.lab μ (L.star F) t (M.star F))
  /-- ∃, for a label term -/
  | exLab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {M : LTyRD16 T.parts (A :: Γ) k} {t : CTm9BA T Γ ξ l (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L.wk t.wkG M) → Graded.CDer Sg 𝓔 Ax (.lab μ L t M.ex)
  /-- jump -/
  | app (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T (A :: Γ)}
      {φ : Fx} {t : CTm9BA T Γ ξ l (.lab (.arr A))} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t (.arr A P φ)) → (v : Tm S .pure ξ.ctx A) → φ.le (𝓔.fx ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.app t v) (P.subst v.lg) ε)
  | let_ (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx A} {r : CTm9BA T (A :: Γ) ξ.c l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r (P.wk.and (AssnD16.eqTop v.lg)) (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.let_ v r) P ε)
  | letpair (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty}
      {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.prod A B)} {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v.lg)) (𝓔.wk (𝓔.wk ε))) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.letpair v r) P ε)
  | case (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty}
      {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.sum A B)} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
      {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
      {ε ε' : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r₁ (P.wk.and (AssnD16.inlTop v.lg)) (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r₂ (P.wk.and (AssnD16.inrTop v.lg)) (𝓔.wk ε')) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.case v r₁ r₂) P (𝓔.join ε ε'))
  | abort (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      (v : Tm S .pure ξ.ctx .zero) : Graded.CDer Sg 𝓔 Ax (.reg μ L (.abort v) P 𝓔.one)
  | sletReg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {P : CAssnD16 T Γ} {t : CTm9BA T Γ ξ l (.lab k)} {r : CTm9BA T Γ ξ k .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M) → Graded.CDer Sg 𝓔 Ax (.reg μ M r P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.slet t r) P ε)
  | conseq (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P P' : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε) → P'.Entails P → Graded.CDer Sg 𝓔 Ax (.reg μ L r P' ε)
  | narrowReg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L' : LTyRD16 T.parts Γ l}
      {P : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε) → SubDD16 L' L → Graded.CDer Sg 𝓔 Ax (.reg μ L' r P ε)
  | or (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P P' : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg}
      {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε) → Graded.CDer Sg 𝓔 Ax (.reg μ L r P' ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L r (P.or P') ε)
  | bot (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r : CTm9BA T Γ ξ l .reg} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r .bot 𝓔.one)
  | frameReg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε) → (F : CAssnD16 T Γ) →
      Graded.CDer Sg 𝓔 Ax (.reg μ (L.star F) r (P.star F) ε)
  /-- ∃, for a region -/
  | exReg (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T (A :: Γ)}
      {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r.wkG P (𝓔.wk ε)) → Graded.CDer Sg 𝓔 Ax (.reg μ L r P.ex ε)
  /-- forget-↓, for a region -/
  | forgetReg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg .tot L r P ε) → Graded.CDer Sg 𝓔 Ax (.reg .part L r P ε)
  /-- op: the specification of the action, beside a frame. -/
  | op (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f))
      (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ} {r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg}
      {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r ((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk) (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.op f v r) ((liftAD16 T ((Sg.sp f).preAt v.lg e)).star F)
        (𝓔.seq (𝓔.act f v.lg) ε))
  | opFresh (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ}
      {r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg} {ε : 𝓔.E Γ} : Sg.fresh f →
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r (((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk).and AssnD16.fresh)
        (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.op f v r) ((liftAD16 T ((Sg.sp f).preAt v.lg e)).star F)
        (𝓔.seq (𝓔.act f v.lg) ε))
  /-- observe: `P` is functional, where the precondition `P[e/y] ∗ F` holds. -/
  | observe (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
      {F : CAssnD16 T Γ} {r : CTm9BA T (A :: Γ) ξ.g l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e)) (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.observe A P r) ((liftAD16 T (P.subst e)).star F) (𝓔.seq 𝓔.observe ε))
  /-- fork, in the partial mode.  The child has one exit, at which it has `obs(_) ∗ Q`.  `P` is
  precise, where the precondition `P ∗ F` holds.  The child is typed with a pure assertion `Φ`
  that the precondition `P ∗ F` entails: at `(obs(n, ∅) ∗ P) ∧ Φ` (decision 43).  The strongest
  one is `⌈P ∗ F⌉`, "`P ∗ F` has a state" (`CDerOn.fork_ceil`). -/
  | fork {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P Q : FmlInD16 T Γ}
      {F Φ : CAssnD16 T Γ}
      {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
      {εc ε : 𝓔.E Γ} :
      Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      Graded.CDer Sg 𝓔 Ax (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε)))
  /-- fork, in the total mode.  The child ends with no lock, and `P` has no held cell, where the
  precondition `P ∗ F` holds.  The child is typed at `(obs(n, ∅) ∗ P) ∧ Φ`, as in `fork`. -/
  | forkTotal {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P Q : FmlInD16 T Γ}
      {F Φ : CAssnD16 T Γ}
      {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
      {εc ε : 𝓔.E Γ} :
      Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p) →
      Graded.CDer Sg 𝓔 Ax (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc) →
      Graded.CDer Sg 𝓔 Ax (.reg .tot L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε)))
  /-- join, in the partial mode. -/
  | join {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L r (Q.assn.star F) ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.join v r) ((handleD16 v.lg Q).star F) (𝓔.seq (𝓔.joinT v.lg) ε))
  /-- join, in the total mode.  The level of `Q` is below the level of the thread and below its
  lockset. -/
  | joinTotal {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {ε : 𝓔.E Γ} :
      Below Q.lv m O → Graded.CDer Sg 𝓔 Ax (.reg .tot L r (((obsAD16 T Γ m O).star Q.assn).star F) ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .tot L (.join v r) (((obsAD16 T Γ m O).star (handleD16 v.lg Q)).star F)
        (𝓔.seq (𝓔.joinT v.lg) ε))
  /-- detach, for a formula whose meaning has only the empty part. -/
  | detach (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → Graded.CDer Sg 𝓔 Ax (.reg μ L r F ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.detach v r) ((handleD16 v.lg Q).star F) (𝓔.seq (𝓔.detach v.lg) ε))
  /-- newlock: `R` is precise, and in the total mode has no held cell, where the precondition
  `R ∗ F` holds. -/
  | newlock (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {r : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg} {ε : 𝓔.E Γ} :
      (∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ)) →
      (μ = .tot → ∀ γ, ((R.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (R.at γ), NoHeld p) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)
        (𝓔.wk ε)) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.newlock R r) (R.assn.star F) (𝓔.seq 𝓔.newlock ε))
  | acquire (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {ε : 𝓔.E Γ} : (μ = .tot → Below R.lv m O) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L r ((((obsAD16 T Γ m (insert R.lv O)).star R.assn).star
        (heldAD16 x hx hx' v.lg R)).star F) ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.acquire v r) (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v.lg R)).star F)
        (𝓔.seq (𝓔.acquire v.lg) ε))
  /-- acquire, of a lock that the thread owns whole. -/
  | acquire1 (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {ε : 𝓔.E Γ} : (μ = .tot → Below R.lv m O) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L r ((((obsAD16 T Γ m (insert R.lv O)).star R.assn).star
        (heldAD16 1 one_pos (le_refl 1) v.lg R)).star F) ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.acquire v r)
        (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F)
        (𝓔.seq (𝓔.acquire1 v.lg) ε))
  | release (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {ε : 𝓔.E Γ} :
      (μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L r (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v.lg R)).star F)
          ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.release v r)
        ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v.lg R)).star F)
        (𝓔.seq (𝓔.release v.lg) ε))
  | destroy (μ : Mode)
      {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {R : FmlInD16 T Γ} {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r (R.assn.star F) ε) →
      Graded.CDer Sg 𝓔 Ax (.reg μ L (.destroy v r) ((lockAD16 1 one_pos (le_refl 1) v.lg R).star F)
        (𝓔.seq (𝓔.destroy v.lg) ε))
  /-- sub-effect -/
  | subEffectReg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {P : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε) → 𝓔.le P ε ε' → Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε')
  /-- then, for a region: a region typed with exits that do `L` can be used where `δ` is done
  after them. -/
  | thenReg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε) → (δ : 𝓔.E Γ) →
      Graded.CDer Sg 𝓔 Ax (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  /-- then, for a label term -/
  | thenLab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M) → (δ : 𝓔.E Γ) →
      Graded.CDer Sg 𝓔 Ax (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  /-- ro-inv.  `ro(ε)` is about the labels that `r` reaches as well; `δ` is what is done after. -/
  | roInv (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε) → 𝓔.pred .ro ε → (F' F : CAssnD16 T Γ) → (δ : 𝓔.E Γ) →
      Graded.CDer Sg 𝓔 Ax (.reg μ (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) (𝓔.seq ε δ))
  /-- eq-effect, for a region: `r` has the effect of a region `r'` that it is equal to, by an
  equation derived without a law of threads.  The first premise gives the mode; its effect is
  discarded. -/
  | eqEffectReg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {P : CAssnD16 T Γ}
      {r r' : CTm9BA T Γ ξ l .reg} {ε₀ ε : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε₀) → Graded.CDer Sg 𝓔 Ax (.eqReg false L r r' P) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L r' P ε) → Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε)
  /-- eq-effect, for a label term: `M₀` is `M` with other effects. -/
  | eqEffectLab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M₀ M : LTyRD16 T.parts Γ k} {t t' : CTm9BA T Γ ξ l (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M₀) → M₀.set Fx.none = M.set Fx.none →
      Graded.CDer Sg 𝓔 Ax (.eqLab false L t t' M) → Graded.CDer Sg 𝓔 Ax (.lab .part L t' M) →
      Graded.CDer Sg 𝓔 Ax (.lab μ L t M)
  -- equality (equations.md §4)
  -- 4.3, regions
  | reflReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}
      {ε : 𝓔.E Γ} : Graded.CDer Sg 𝓔 Ax (.reg .part L r P ε) → Graded.CDer Sg 𝓔 Ax (.eqReg b L r r P)
  | symmReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) → Graded.CDer Sg 𝓔 Ax (.eqReg b L r' r P)
  | transReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' r'' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) → Graded.CDer Sg 𝓔 Ax (.eqReg b L r' r'' P) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r'' P)
  | eqConseq {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P P' : CAssnD16 T Γ} : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) → P'.Entails P →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P')
  | eqNarrowReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L' : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) → SubDD16 L' L →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L' r r' P)
  | eqOr {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P P' : CAssnD16 T Γ} : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) → Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' (P.or P'))
  | eqEx {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T (A :: Γ)} : Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk r.wkG r'.wkG P) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P.ex)
  | eqBot {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' .bot)
  | eqFrameReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) → (F : CAssnD16 T Γ) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b (L.star F) r r' (P.star F))
  /-- an equation does not depend on the effects of its label types -/
  | effReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L' : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) → L.set Fx.none = L'.set Fx.none →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L' r r' P)
  -- 4.3, label terms
  | reflLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {t : CTm9BA T Γ ξ l (.lab k)}
      {M : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.lab .part L t M) → Graded.CDer Sg 𝓔 Ax (.eqLab b L t t M)
  | symmLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {t t' : CTm9BA T Γ ξ l (.lab k)}
      {M : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) → Graded.CDer Sg 𝓔 Ax (.eqLab b L t' t M)
  | transLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {t t' t'' : CTm9BA T Γ ξ l (.lab k)}
      {M : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t' t'' M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t'' M)
  | eqSubLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {t t' : CTm9BA T Γ ξ l (.lab k)}
      {M M' : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) → SubDD16 M M' →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M')
  | eqNarrowLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L L' : LTyRD16 T.parts Γ l}
      {t t' : CTm9BA T Γ ξ l (.lab k)}
      {M : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) → SubDD16 L' L →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L' t t' M)
  | eqFrameLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {t t' : CTm9BA T Γ ξ l (.lab k)}
      {M : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) → (F : CAssnD16 T Γ) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b (L.star F) t t' (M.star F))
  | effLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L L' : LTyRD16 T.parts Γ l}
      {t t' : CTm9BA T Γ ξ l (.lab k)}
      {M M' : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) →
      L.set Fx.none = L'.set Fx.none → M.set Fx.none = M'.set Fx.none →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L' t t' M')
  /-- eq-meet: an equation at `M` and at `M'` is one at `M ∧ M'` -/
  | eqMeet {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {t t' : CTm9BA T Γ ξ l (.lab k)}
      {M M' : LTyRD16 T.parts Γ k} : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M') → Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' (M.meet M'))
  /-- eq-∃, for label terms -/
  | eqExLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {M : LTyRD16 T.parts (A :: Γ) k} {t t' : CTm9BA T Γ ξ l (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L.wk t.wkG t'.wkG M) → Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M.ex)
  -- 4.4
  | congFst {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k'} {t t' : CTm9BA T Γ ξ l (.lab (.prod k k'))} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' (.prod M₁ M₂)) → Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fst t) (.fst t') M₁)
  | congSnd {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k'} {t t' : CTm9BA T Γ ξ l (.lab (.prod k k'))} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' (.prod M₁ M₂)) → Graded.CDer Sg 𝓔 Ax (.eqLab b L (.snd t) (.snd t') M₂)
  | congPair {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M₁ : LTyRD16 T.parts Γ k}
      {M₂ : LTyRD16 T.parts Γ k'} {t t' : CTm9BA T Γ ξ l (.lab k)} {s s' : CTm9BA T Γ ξ l (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M₁) → Graded.CDer Sg 𝓔 Ax (.eqLab b L s s' M₂) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.pair t s) (.pair t' s') (.prod M₁ M₂))
  | congLam {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T (A :: Γ)}
      {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} (φ : Fx) : Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk r r' P) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.lam r) (.lam r') (.arr A P φ))
  | congFix {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {K : LTyRD16 T.parts Γ k}
      {M : LTyRD16 T.parts Γ k'} {s s' : CTm9BA T Γ ξ l (.lab k)}
      {t t' : CTm9BA T Γ ξ (.prod k k') (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L s s' K) → Graded.CDer Sg 𝓔 Ax (.eqLab b (.prod K M) t t' M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix s t) (.fix s' t') M)
  | congSletLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {K : LTyRD16 T.parts Γ k'} {t t' : CTm9BA T Γ ξ l (.lab k)} {s s' : CTm9BA T Γ ξ k (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) → Graded.CDer Sg 𝓔 Ax (.eqLab b M s s' K) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.slet t s) (.slet t' s') K)
  | congApp {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T (A :: Γ)}
      {φ : Fx} {t t' : CTm9BA T Γ ξ l (.lab (.arr A))} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' (.arr A P φ)) → (v : Tm S .pure ξ.ctx A) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.app t v) (.app t' v) (P.subst v.lg))
  | congLet {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx A} {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk r r' (P.wk.and (AssnD16.eqTop v.lg))) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.let_ v r) (.let_ v r') P)
  | congLetpair {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty}
      {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.prod A B)} {r r' : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk.wk r r' (P.wk.wk.and (AssnD16.pairTop v.lg))) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.letpair v r) (.letpair v r') P)
  | congOp {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ}
      {r r' : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk r r' ((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.op f v r) (.op f v r') ((liftAD16 T ((Sg.sp f).preAt v.lg e)).star F))
  | congOpFresh {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssnD16 T Γ}
      {r r' : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg} : Sg.fresh f →
      Graded.CDer Sg 𝓔 Ax
        (.eqReg b L.wk r r' (((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk).and AssnD16.fresh)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.op f v r) (.op f v r') ((liftAD16 T ((Sg.sp f).preAt v.lg e)).star F))
  | congCase {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty}
      {P : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.sum A B)} {r₁ r₁' : CTm9BA T (A :: Γ) ξ.c l .reg}
      {r₂ r₂' : CTm9BA T (B :: Γ) ξ.c l .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk r₁ r₁' (P.wk.and (AssnD16.inlTop v.lg))) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk r₂ r₂' (P.wk.and (AssnD16.inrTop v.lg))) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.case v r₁ r₂) (.case v r₁' r₂') P)
  | congSletReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {P : CAssnD16 T Γ} {t t' : CTm9BA T Γ ξ l (.lab k)} {r r' : CTm9BA T Γ ξ k .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) → Graded.CDer Sg 𝓔 Ax (.eqReg b M r r' P) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.slet t r) (.slet t' r') P)
  -- 4.5
  | andBeta1 {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ l (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.fst (.pair t s)) M) → Graded.CDer Sg 𝓔 Ax (.lab .part L t M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fst (.pair t s)) t M)
  | andBeta2 {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k'}
      {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ l (.lab k')} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.snd (.pair t s)) M) → Graded.CDer Sg 𝓔 Ax (.lab .part L s M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.snd (.pair t s)) s M)
  | andEta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ (.prod k k')}
      {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.pair (.fst t) (.snd t)) M) → Graded.CDer Sg 𝓔 Ax (.lab .part L t M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.pair (.fst t) (.snd t)) t M)
  | topEta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ .top}
      {t : CTm9BA T Γ ξ l (.lab .top)} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L t M) → Graded.CDer Sg 𝓔 Ax (.lab (ξ := ξ) .part L .top M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L t .top M)
  | arrEta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {M : LTyRD16 T.parts Γ (.arr A)} {t : CTm9BA T Γ ξ l (.lab (.arr A))} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.lam (.app t.wk (.var .z))) M) → Graded.CDer Sg 𝓔 Ax (.lab .part L t M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.lam (.app t.wk (.var .z))) t M)
  | stoupBetaLab {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {t : CTm9BA T Γ ξ l (.lab k')} {s : CTm9BA T Γ ξ k' (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.slet t s) M) → Graded.CDer Sg 𝓔 Ax (.lab .part L (s.ssubst t) M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.slet t s) (s.ssubst t) M)
  | arrBeta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A : S.Ty} {r : CTm9BA T (A :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx A} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.app (.lam r) v) P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P)
  | letBeta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A : S.Ty} {r : CTm9BA T (A :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx A} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.let_ v r) P ε) → Graded.CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.let_ v r) (r.subst₁ v) P)
  | prodBeta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg} {v : Tm S .pure ξ.ctx A}
      {w : Tm S .pure ξ.ctx B} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.letpair (.pair v w) r) P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (r.subst₂ v w) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P)
  | prodEta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {r : CTm9BA T (.prod A B :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx (.prod A B)} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.letpair v (r.subst MSubst.pair)) P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.letpair v (r.subst MSubst.pair)) (r.subst₁ v) P)
  | sumBetaL {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
      {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.case (.inl v) r₁ r₂) P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (r₁.subst₁ v) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P)
  | sumBetaR {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
      {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.case (.inr v) r₁ r₂) P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (r₂.subst₁ v) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P)
  | sumEta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)} {r : CTm9BA T (.sum A B :: Γ) ξ.c l .reg} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L
        (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L
        (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P)
  | stoupBetaReg {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
      {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ} {t : CTm9BA T Γ ξ l (.lab k)} {r : CTm9BA T Γ ξ k .reg} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L (.slet t r) P ε) → Graded.CDer Sg 𝓔 Ax (.reg .part L (r.ssubst t) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.slet t r) (r.ssubst t) P)
  | zeroEta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {r r' : CTm9BA T Γ ξ l .reg} (u : Tm S .pure Γ .zero) :
      Graded.CDer Sg 𝓔 Ax (.reg .part L r P ε) → Graded.CDer Sg 𝓔 Ax (.reg .part L r' P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P)
  /-- `rewrite`: `Γ ; P ⊢ v = w` gives `r[v/z] = r[w/z]` at `P` -/
  | rewrite {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ}
      {A : S.Ty} {v w : Tm S .pure ξ.ctx A} (r : CTm9BA T (A :: Γ) ξ.c l .reg) :
      (∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε) → Graded.CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ w) P ε') →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.subst₁ v) (r.subst₁ w) P)
  -- 4.6
  | fixBeta {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {s : CTm9BA T Γ ξ l (.lab k')} {t : CTm9BA T Γ ξ (.prod k' k) (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.fix s t) M) →
      Graded.CDer Sg 𝓔 Ax (.lab .part L (t.ssubst (.pair s (.fix s t))) M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix s t) (t.ssubst (.pair s (.fix s t))) M)
  | fixNat {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' k'' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {s : CTm9BA T Γ ξ l (.lab k'')} {u : CTm9BA T Γ ξ k'' (.lab k')}
      {t : CTm9BA T Γ ξ (.prod k' k) (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.fix (u.ssubst s) t) M) →
      Graded.CDer Sg 𝓔 Ax (.lab .part L
        (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
        (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M)
  | fixDiag {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {M : LTyRD16 T.parts Γ k}
      {s : CTm9BA T Γ ξ l (.lab k')} {t : CTm9BA T Γ ξ (.prod (.prod k' k) k) (.lab k)} :
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.fix s (.fix .stoup t)) M) →
      Graded.CDer Sg 𝓔 Ax (.lab .part L (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
        (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M)
  /-- `fix-unique`: `≺` is well-founded, `s : K`, and the body goes from `M` at `n` to `K` or to `M` at a
  smaller `m` -/
  | fixUnique {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l} {O : S.Ty}
      {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {s : CTm9BA T Γ ξ l (.lab k)}
      {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} {u : CTm9BA T Γ ξ l (.lab k')}
      (ρ : T.parts.ty O → T.parts.ty O → Prop)
      (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
      WellFounded ρ → Graded.CDer Sg 𝓔 Ax (.lab .part L s K) →
      Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K.wk (M.lower ρ hρ)) t.wkG M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L u (t.ssubst (.pair s u)) M.ex) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L u (.fix s t) M.ex)
  /-- `fix-unif`, uniformity: `h` is pure, and `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]` at `M` gives
  `fix s (k. t) = h[fix s (k. t')/k]` at `M` -/
  | fixUnif {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'}
      {s : CTm9BA T Γ ξ l (.lab k)} {h : CTm9BA T Γ ξ m' (.lab m)} {t : CTm9BA T Γ ξ (.prod k m) (.lab m)}
      {t' : CTm9BA T Γ ξ (.prod k m') (.lab m')} :
      h.Pure → Graded.CDer Sg 𝓔 Ax (.lab .part L s K) → Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M) t M) →
      Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M') t' M') → Graded.CDer Sg 𝓔 Ax (.lab .part M' h M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b (.prod K M')
        (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix s t) (h.ssubst (.fix s t')) M)
  /-- `fix-unif` for names: the rule `fix-unif` for an `h` that keeps the names of `M`.  The
  equality of pools has what this rule asks (decision 46). -/
  | fixUnifN {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy} {L : LTyRD16 T.parts Γ l}
      {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ m} {M' : LTyRD16 T.parts Γ m'}
      {s : CTm9BA T Γ ξ l (.lab k)} {h : CTm9BA T Γ ξ m' (.lab m)} {t : CTm9BA T Γ ξ (.prod k m) (.lab m)}
      {t' : CTm9BA T Γ ξ (.prod k m') (.lab m')} :
      h.Pure → h.KeepsNames M → Graded.CDer Sg 𝓔 Ax (.lab .part L s K) →
      Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M) t M) →
      Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M') t' M') → Graded.CDer Sg 𝓔 Ax (.lab .part M' h M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b (.prod K M')
        (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) →
      Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix s t) (h.ssubst (.fix s t')) M)
  | congObserve {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : AssnD16 I (A :: Γ)}
      {F : CAssnD16 T Γ} {r r' : CTm9BA T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
      Graded.CDer Sg 𝓔 Ax
        (.eqReg b L.wk r r' (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.observe A P r) (.observe A P r') ((liftAD16 T (P.subst e)).star F))
  | ghostAssnObserve {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {ε : 𝓔.E Γ}
      {A : S.Ty}
      {P P' : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ} (r : CTm9BA T (A :: Γ) ξ.g l .reg) :
      (∀ γ, P.sat γ = P'.sat γ) → Graded.CDer Sg 𝓔 Ax (.reg .part L (.observe A P r) F ε) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.observe A P r) (.observe A P' r) F)
  -- 4.10
  /-- `det`: `r` is not blocked, `r'` is typed in the total mode at an effect that is deterministic
  and not blocked, and `r ≲ r'`: the ghost choice of `r` and `r'` is equal to `r'` -/
  | det {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
      {r r' : CTm9BA T Γ ξ l .reg} {ε ε' : 𝓔.E Γ} :
      Graded.CDer Sg 𝓔 Ax (.reg .part L r P ε) → 𝓔.pred .nb ε →
      Graded.CDer Sg 𝓔 Ax (.reg .tot L r' P ε') → 𝓔.pred .det ε' → 𝓔.pred .nb ε' →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (CTm9BA.choice r r') r' P) → Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P)
  -- 4.12
  /-- cong-fork: the children are equal at `(obs(n, ∅) ∗ P) ∧ Φ`, a precondition at which the
  rule `fork` types them: `Φ` is pure and the precondition `P ∗ F` entails it. -/
  | congFork {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {P Q : FmlInD16 T Γ}
      {F Φ : CAssnD16 T Γ}
      {φ : Fx} {c c' : CTm9BA T Γ ξ (.arr .unit) .reg} {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} :
      Φ.IsPure → (P.assn.star F).Entails Φ →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F))
  | congJoin {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {Q : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {r r' : CTm9BA T Γ ξ l .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' (Q.assn.star F)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.join v r) (.join v r') ((handleD16 v.lg Q).star F))
  | congDetach {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {Q : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {r r' : CTm9BA T Γ ξ l .reg} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' F) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.detach v r) (.detach v r') ((handleD16 v.lg Q).star F))
  | congNewlock {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {R : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {r r' : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg} :
      (∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ)) →
      Graded.CDer Sg 𝓔 Ax
        (.eqReg b L.wk r r' ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.newlock R r) (.newlock R r') (R.assn.star F))
  | congAcquire {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {R : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {r r' : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' ((((obsAD16 T Γ m (insert R.lv O)).star R.assn).star
        (heldAD16 x hx hx' v.lg R)).star F)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.acquire v r) (.acquire v r')
        (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v.lg R)).star F))
  | congRelease {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {R : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {r r' : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      Graded.CDer Sg 𝓔 Ax
        (.eqReg b L r r' (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v.lg R)).star F)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.release v r) (.release v r')
        ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v.lg R)).star F))
  | congDestroy {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {R : FmlInD16 T Γ}
      {F : CAssnD16 T Γ}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {r r' : CTm9BA T Γ ξ l .reg} :
      Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' (R.assn.star F)) →
      Graded.CDer Sg 𝓔 Ax (.eqReg b L (.destroy v r) (.destroy v r')
        ((lockAD16 1 one_pos (le_refl 1) v.lg R).star F))
  /-- an instance of a law, with the typings of its two sides -/
  | law {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}
      {ε ε' : 𝓔.E Γ} {Ty : Graded.CJudg T 𝓔 → Prop} : Graded.CLaw 𝓔 Ax Ty b L r r' P →
      (∀ j, Ty j → Graded.CDer Sg 𝓔 Ax j) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L r P ε) →
      Graded.CDer Sg 𝓔 Ax (.reg .part L r' P ε') → Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P)

end Ref

end SSA
