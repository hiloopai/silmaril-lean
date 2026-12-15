module

public import Silmaril.SSA.Krishnaswami.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Rules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules of typing and of equality, one definition (notes/concurrent/theorems.md (S10))

`CDer Sg 𝓔 Ax : CJudg T 𝓔 → Prop` is one inductive family over the four forms of judgement of
`Conc/Judg.lean`: the typing of a region and of a label term, each in a mode, and the equation of
two regions and of two label terms, each with a flag that says whether the laws of threads are
allowed.  Typing and equality are defined together because the rule `eq-effect` of typing has an
equation as a premise, and the rules of equality have typings as premises.

* The rules of typing: the rules of label terms and of regions of syntax.md 3.5 and 3.6, the rules
  of actions and ghost steps of 3.6 and 3.8, the rules `sub-effect`, `then` and `ro-inv` of 3.9,
  the rules of the total mode of 3.10, and the seven rules of threads and locks of 3.11.  A rule
  with a mode `μ` holds in both modes.  `fix`, `inhale`, and the weaker `fork` and `join` are for
  the partial mode.  `fixTotal`, `inhaleTotal`, `forkTotal` and `joinTotal` are for the total mode.
  `forgetLab` and `forgetReg` go from the total mode to the partial mode.  `acquire1` is `acquire`
  at the share `1`, with the effect `⟨acquire₁(v)⟩ · ε`.
* `eqEffectReg`, `eqEffectLab`: the two rules `eq-effect` of syntax.md 3.9.  The equation is at the
  flag `false`: it is derived without a law of threads.  The term that gets the effect is typed in
  the mode `μ` of the conclusion, at another effect; the term that has the effect is typed in the
  partial mode.
* The rules of equality of equations.md §4, each at every flag `b`.  A rule of equality whose name
  is that of a rule of typing has the prefix `eq`: `eqConseq`, `eqNarrowReg`, `eqOr`, `eqEx`,
  `eqBot`, `eqFrameReg`, `eqSubLab`, `eqNarrowLab`, `eqFrameLab`.
* `law`: an instance of a law of `Conc/EqLaw.lean`, with the typings of its two sides.  The law
  schemas `CLaw 𝓔 Ax Ty b L r r' P` have the predicate `Ty` of the typings they ask as a
  parameter; the rule gives a law whose typings are derivable.  So the laws are stated once, apart
  from the family, and the family is not nested in another inductive type.  `CDer.law'` of
  `Conc/Eq.lean` is the rule with `Ty` the family itself.

`Ax` is the set of axioms of equality.  It is a parameter of typing too, since a typing can depend
on an equation.

Not here: `refill↓` and `new-inhale↓` are not rules beside another thread (syntax.md 3.10).

The two halves have names: a typing is `CDer Sg 𝓔 Ax (.reg μ L r P ε)` or `(.lab μ L t M)`, and
`CEq Sg 𝓔 Ax b j` of `Conc/Eq.lean` is the family at an equation.  `Conc/MetaRules.lean` makes the
family with a set of rule names as a parameter, `CDerOn`, and `CDerOn.typing` there says that a
typing derived without `eq-effect` has no rule of equality in its derivation.  Soundness is in
`Conc/Sound.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The rules of typing and of equality, one definition. -/
inductive CDer (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) : CJudg T 𝓔 → Prop
  -- typing (syntax.md §3)
  | stoup (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} :
      CDer Sg 𝓔 Ax (.lab μ L .stoup L)
  | fst (μ : Mode) {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab (.prod k k'))} :
      CDer Sg 𝓔 Ax (.lab μ L t (.prod M₁ M₂)) → CDer Sg 𝓔 Ax (.lab μ L (.fst t) M₁)
  | snd (μ : Mode) {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab (.prod k k'))} :
      CDer Sg 𝓔 Ax (.lab μ L t (.prod M₁ M₂)) → CDer Sg 𝓔 Ax (.lab μ L (.snd t) M₂)
  | pair (μ : Mode) {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} :
      CDer Sg 𝓔 Ax (.lab μ L t M₁) → CDer Sg 𝓔 Ax (.lab μ L s M₂) →
      CDer Sg 𝓔 Ax (.lab μ L (.pair t s) (.prod M₁ M₂))
  | top (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} :
      CDer Sg 𝓔 Ax (.lab μ L .top .top)
  /-- ⇒-intro -/
  | lam (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)} :
      CDer Sg 𝓔 Ax (.reg μ L.wk r P ε) → CDer Sg 𝓔 Ax (.lab μ L (.lam r) (.arr A P (𝓔.fx ε)))
  /-- fix: the body is checked against `M` assuming `M`. -/
  | fix {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k'} {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k k') (.lab k')} :
      CDer Sg 𝓔 Ax (.lab .part L s K) → CDer Sg 𝓔 Ax (.lab .part (.prod K M) t M) →
      CDer Sg 𝓔 Ax (.lab .part L (.fix s t) M)
  /-- fix↓: the body is checked against `M` at `n` assuming `M` at a smaller `m`. -/
  | fixTotal {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {O : S.Ty}
      {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {s : CTm T Γ l (.lab k)}
      {t : CTm T Γ (.prod k k') (.lab k')} (ρ : T.parts.ty O → T.parts.ty O → Prop)
      (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
      WellFounded ρ → CDer Sg 𝓔 Ax (.lab .tot L s K) →
      CDer Sg 𝓔 Ax (.lab .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) →
      CDer Sg 𝓔 Ax (.lab .tot L (.fix s t) M.ex)
  /-- forget-↓, for a label term -/
  | forgetLab {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} : CDer Sg 𝓔 Ax (.lab .tot L t M) → CDer Sg 𝓔 Ax (.lab .part L t M)
  | sletLab (μ : Mode) {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)} {s : CTm T Γ k (.lab k')} :
      CDer Sg 𝓔 Ax (.lab μ L t M) → CDer Sg 𝓔 Ax (.lab μ M s K) →
      CDer Sg 𝓔 Ax (.lab μ L (.slet t s) K)
  | subLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M M' : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} : CDer Sg 𝓔 Ax (.lab μ L t M) → SubD M M' →
      CDer Sg 𝓔 Ax (.lab μ L t M')
  | narrowLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} : CDer Sg 𝓔 Ax (.lab μ L t M) → SubD L' L →
      CDer Sg 𝓔 Ax (.lab μ L' t M)
  | meet (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M M' : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} :
      CDer Sg 𝓔 Ax (.lab μ L t M) → CDer Sg 𝓔 Ax (.lab μ L t M') →
      CDer Sg 𝓔 Ax (.lab μ L t (M.meet M'))
  | frameLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} :
      CDer Sg 𝓔 Ax (.lab μ L t M) → (F : CAssn T Γ) → CDer Sg 𝓔 Ax (.lab μ (L.star F) t (M.star F))
  /-- ∃, for a label term -/
  | exLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {M : LTyR T.parts (A :: Γ) k} {t : CTm T Γ l (.lab k)} :
      CDer Sg 𝓔 Ax (.lab μ L.wk t.wk M) → CDer Sg 𝓔 Ax (.lab μ L t M.ex)
  /-- jump -/
  | app (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {φ : Fx} {t : CTm T Γ l (.lab (.arr A))} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.lab μ L t (.arr A P φ)) → (v : Tm S .pure Γ A) → φ.le (𝓔.fx ε) →
      CDer Sg 𝓔 Ax (.reg μ L (.app t v) (P.subst v) ε)
  | let_ (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ A} {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L (.let_ v r) P ε)
  | letpair (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.prod A B)} {r : CTm T (B :: A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) →
      CDer Sg 𝓔 Ax (.reg μ L (.letpair v r) P ε)
  | case (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.sum A B)} {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
      {ε ε' : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε')) →
      CDer Sg 𝓔 Ax (.reg μ L (.case v r₁ r₂) P (𝓔.join ε ε'))
  | abort (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      (v : Tm S .pure Γ .zero) : CDer Sg 𝓔 Ax (.reg μ L (.abort v) P 𝓔.one)
  | sletReg (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.lab μ L t M) → CDer Sg 𝓔 Ax (.reg μ M r P ε) →
      CDer Sg 𝓔 Ax (.reg μ L (.slet t r) P ε)
  | conseq (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P P' : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε) → P'.Entails P → CDer Sg 𝓔 Ax (.reg μ L r P' ε)
  | narrowReg (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L L' : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε) → SubD L' L → CDer Sg 𝓔 Ax (.reg μ L' r P ε)
  | or (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P P' : CAssn T Γ} {r : CTm T Γ l .reg}
      {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε) → CDer Sg 𝓔 Ax (.reg μ L r P' ε) →
      CDer Sg 𝓔 Ax (.reg μ L r (P.or P') ε)
  | bot (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} :
      CDer Sg 𝓔 Ax (.reg μ L r .bot 𝓔.one)
  | frameReg (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε) → (F : CAssn T Γ) →
      CDer Sg 𝓔 Ax (.reg μ (L.star F) r (P.star F) ε)
  /-- ∃, for a region -/
  | exReg (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T (A :: Γ)}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L.wk r.wk P (𝓔.wk ε)) → CDer Sg 𝓔 Ax (.reg μ L r P.ex ε)
  /-- forget-↓, for a region -/
  | forgetReg {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg .tot L r P ε) → CDer Sg 𝓔 Ax (.reg .part L r P ε)
  /-- op: the specification of the action, beside a frame. -/
  | op (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp} (v : Tm S .pure Γ (S.esrc f))
      (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
      {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L.wk r ((liftA T ((Sg.sp f).postAt v e)).star F.wk) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L (.op f v r) ((liftA T ((Sg.sp f).preAt v e)).star F)
        (𝓔.seq (𝓔.act f v) ε))
  | opFresh (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {r : CTm T (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} : Sg.fresh f →
      CDer Sg 𝓔 Ax (.reg μ L.wk r (((liftA T ((Sg.sp f).postAt v e)).star F.wk).and Assn.fresh)
        (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L (.op f v r) ((liftA T ((Sg.sp f).preAt v e)).star F)
        (𝓔.seq (𝓔.act f v) ε))
  | inhale {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg .part L.wk r ((liftA T P).star F.wk) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg .part L (.inhale A P r) F (𝓔.seq 𝓔.inhale ε))
  /-- inhale↓: `P` is available. -/
  | inhaleTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E Γ} : P.Avail →
      CDer Sg 𝓔 Ax (.reg .tot L.wk r ((liftA T P).star F.wk) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg .tot L (.inhale A P r) F (𝓔.seq 𝓔.inhale ε))
  | exhale (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) →
      CDer Sg 𝓔 Ax (.reg μ L.wk r (F.wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L (.exhale A P r) ((liftA T (P.subst e)).star F) (𝓔.seq 𝓔.exhale ε))
  | observe (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Functional) →
      CDer Sg 𝓔 Ax (.reg μ L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L (.observe A P r) ((liftA T (P.subst e)).star F) (𝓔.seq 𝓔.observe ε))
  | new (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T (.base I.loc :: Γ) l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L.wk r (P.wk.and Assn.fresh) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L (.new r) P (𝓔.seq 𝓔.new ε))
  /-- fork, in the partial mode.  The child has one exit, at which it has `obs(_) ∗ Q`. -/
  | fork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
      {εc ε : 𝓔.E Γ} :
      (∀ γ, Precise T.sem (P.at γ)) →
      CDer Sg 𝓔 Ax (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
        ((obsA T Γ Q.lv ∅).star P.assn) εc) →
      CDer Sg 𝓔 Ax (.reg .part L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε)))
  /-- fork, in the total mode.  The child ends with no lock, and `P` has no held cell. -/
  | forkTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
      {εc ε : 𝓔.E Γ} :
      (∀ γ, Precise T.sem (P.at γ)) → (∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p) →
      CDer Sg 𝓔 Ax (.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((obsA T Γ Q.lv ∅).star P.assn) εc) →
      CDer Sg 𝓔 Ax (.reg .tot L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε)))
  /-- join, in the partial mode. -/
  | join {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg .part L r (Q.assn.star F) ε) →
      CDer Sg 𝓔 Ax (.reg .part L (.join v r) ((handle v Q).star F) (𝓔.seq (𝓔.joinT v) ε))
  /-- join, in the total mode.  The level of `Q` is below the level of the thread and below its
  lockset. -/
  | joinTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {ε : 𝓔.E Γ} :
      Below Q.lv m O → CDer Sg 𝓔 Ax (.reg .tot L r (((obsA T Γ m O).star Q.assn).star F) ε) →
      CDer Sg 𝓔 Ax (.reg .tot L (.join v r) (((obsA T Γ m O).star (handle v Q)).star F)
        (𝓔.seq (𝓔.joinT v) ε))
  /-- detach, for a formula whose meaning has only the empty part. -/
  | detach (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → CDer Sg 𝓔 Ax (.reg μ L r F ε) →
      CDer Sg 𝓔 Ax (.reg μ L (.detach v r) ((handle v Q).star F) (𝓔.seq (𝓔.detach v) ε))
  | newlock (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {r : CTm T (.base T.lck :: Γ) l .reg} {ε : 𝓔.E Γ} : (∀ γ, Precise T.sem (R.at γ)) →
      (μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p) →
      CDer Sg 𝓔 Ax (.reg μ L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)
        (𝓔.wk ε)) →
      CDer Sg 𝓔 Ax (.reg μ L (.newlock R r) (R.assn.star F) (𝓔.seq 𝓔.newlock ε))
  | acquire (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {ε : 𝓔.E Γ} : (μ = .tot → Below R.lv m O) →
      CDer Sg 𝓔 Ax (.reg μ L r ((((obsA T Γ m (insert R.lv O)).star R.assn).star
        (heldA x hx hx' v R)).star F) ε) →
      CDer Sg 𝓔 Ax (.reg μ L (.acquire v r) (((obsA T Γ m O).star (lockA x hx hx' v R)).star F)
        (𝓔.seq (𝓔.acquire v) ε))
  /-- acquire, of a lock that the thread owns whole. -/
  | acquire1 (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {ε : 𝓔.E Γ} : (μ = .tot → Below R.lv m O) →
      CDer Sg 𝓔 Ax (.reg μ L r ((((obsA T Γ m (insert R.lv O)).star R.assn).star
        (heldA 1 one_pos (le_refl 1) v R)).star F) ε) →
      CDer Sg 𝓔 Ax (.reg μ L (.acquire v r)
        (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v R)).star F)
        (𝓔.seq (𝓔.acquire1 v) ε))
  | release (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {ε : 𝓔.E Γ} :
      (μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p) →
      CDer Sg 𝓔 Ax (.reg μ L r (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v R)).star F) ε) →
      CDer Sg 𝓔 Ax (.reg μ L (.release v r)
        ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v R)).star F)
        (𝓔.seq (𝓔.release v) ε))
  | destroy (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r (R.assn.star F) ε) →
      CDer Sg 𝓔 Ax (.reg μ L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v R).star F)
        (𝓔.seq (𝓔.destroy v) ε))
  /-- sub-effect -/
  | subEffectReg (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε ε' : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε) → 𝓔.le P ε ε' → CDer Sg 𝓔 Ax (.reg μ L r P ε')
  /-- then, for a region: a region typed with exits that do `L` can be used where `δ` is done
  after them. -/
  | thenReg (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε) → (δ : 𝓔.E Γ) →
      CDer Sg 𝓔 Ax (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  /-- then, for a label term -/
  | thenLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} :
      CDer Sg 𝓔 Ax (.lab μ L t M) → (δ : 𝓔.E Γ) →
      CDer Sg 𝓔 Ax (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  /-- ro-inv.  `ro(ε)` is about the labels that `r` reaches as well; `δ` is what is done after. -/
  | roInv (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε) → 𝓔.pred .ro ε → (F' F : CAssn T Γ) → (δ : 𝓔.E Γ) →
      CDer Sg 𝓔 Ax (.reg μ (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) (𝓔.seq ε δ))
  /-- eq-effect, for a region: `r` has the effect of a region `r'` that it is equal to, by an
  equation derived without a law of threads.  The first premise gives the mode; its effect is
  discarded. -/
  | eqEffectReg (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T Γ l .reg} {ε₀ ε : 𝓔.E Γ} :
      CDer Sg 𝓔 Ax (.reg μ L r P ε₀) → CDer Sg 𝓔 Ax (.eqReg false L r r' P) →
      CDer Sg 𝓔 Ax (.reg .part L r' P ε) → CDer Sg 𝓔 Ax (.reg μ L r P ε)
  /-- eq-effect, for a label term: `M₀` is `M` with other effects. -/
  | eqEffectLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {M₀ M : LTyR T.parts Γ k} {t t' : CTm T Γ l (.lab k)} :
      CDer Sg 𝓔 Ax (.lab μ L t M₀) → M₀.set Fx.none = M.set Fx.none →
      CDer Sg 𝓔 Ax (.eqLab false L t t' M) → CDer Sg 𝓔 Ax (.lab .part L t' M) →
      CDer Sg 𝓔 Ax (.lab μ L t M)
  -- equality (equations.md §4)
  -- 4.3, regions
  | reflReg {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P : CAssn T Γ}
      {ε : 𝓔.E Γ} : CDer Sg 𝓔 Ax (.reg .part L r P ε) → CDer Sg 𝓔 Ax (.eqReg b L r r P)
  | symmReg {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : CDer Sg 𝓔 Ax (.eqReg b L r r' P) → CDer Sg 𝓔 Ax (.eqReg b L r' r P)
  | transReg {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' r'' : CTm T Γ l .reg}
      {P : CAssn T Γ} : CDer Sg 𝓔 Ax (.eqReg b L r r' P) → CDer Sg 𝓔 Ax (.eqReg b L r' r'' P) →
      CDer Sg 𝓔 Ax (.eqReg b L r r'' P)
  | eqConseq {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P P' : CAssn T Γ} : CDer Sg 𝓔 Ax (.eqReg b L r r' P) → P'.Entails P →
      CDer Sg 𝓔 Ax (.eqReg b L r r' P')
  | eqNarrowReg {b : Bool} {Γ : Ctx S} {l : S.LTy} {L L' : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : CDer Sg 𝓔 Ax (.eqReg b L r r' P) → SubD L' L →
      CDer Sg 𝓔 Ax (.eqReg b L' r r' P)
  | eqOr {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P P' : CAssn T Γ} : CDer Sg 𝓔 Ax (.eqReg b L r r' P) → CDer Sg 𝓔 Ax (.eqReg b L r r' P') →
      CDer Sg 𝓔 Ax (.eqReg b L r r' (P.or P'))
  | eqEx {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {r r' : CTm T Γ l .reg}
      {P : CAssn T (A :: Γ)} : CDer Sg 𝓔 Ax (.eqReg b L.wk r.wk r'.wk P) →
      CDer Sg 𝓔 Ax (.eqReg b L r r' P.ex)
  | eqBot {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L r r' .bot)
  | eqFrameReg {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : CDer Sg 𝓔 Ax (.eqReg b L r r' P) → (F : CAssn T Γ) →
      CDer Sg 𝓔 Ax (.eqReg b (L.star F) r r' (P.star F))
  /-- an equation does not depend on the effects of its label types -/
  | effReg {b : Bool} {Γ : Ctx S} {l : S.LTy} {L L' : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : CDer Sg 𝓔 Ax (.eqReg b L r r' P) → L.set Fx.none = L'.set Fx.none →
      CDer Sg 𝓔 Ax (.eqReg b L' r r' P)
  -- 4.3, label terms
  | reflLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : CDer Sg 𝓔 Ax (.lab .part L t M) → CDer Sg 𝓔 Ax (.eqLab b L t t M)
  | symmLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {t t' : CTm T Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : CDer Sg 𝓔 Ax (.eqLab b L t t' M) → CDer Sg 𝓔 Ax (.eqLab b L t' t M)
  | transLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {t t' t'' : CTm T Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : CDer Sg 𝓔 Ax (.eqLab b L t t' M) →
      CDer Sg 𝓔 Ax (.eqLab b L t' t'' M) →
      CDer Sg 𝓔 Ax (.eqLab b L t t'' M)
  | eqSubLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {t t' : CTm T Γ l (.lab k)}
      {M M' : LTyR T.parts Γ k} : CDer Sg 𝓔 Ax (.eqLab b L t t' M) → SubD M M' →
      CDer Sg 𝓔 Ax (.eqLab b L t t' M')
  | eqNarrowLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L L' : LTyR T.parts Γ l}
      {t t' : CTm T Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : CDer Sg 𝓔 Ax (.eqLab b L t t' M) → SubD L' L →
      CDer Sg 𝓔 Ax (.eqLab b L' t t' M)
  | eqFrameLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {t t' : CTm T Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : CDer Sg 𝓔 Ax (.eqLab b L t t' M) → (F : CAssn T Γ) →
      CDer Sg 𝓔 Ax (.eqLab b (L.star F) t t' (M.star F))
  | effLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L L' : LTyR T.parts Γ l}
      {t t' : CTm T Γ l (.lab k)}
      {M M' : LTyR T.parts Γ k} : CDer Sg 𝓔 Ax (.eqLab b L t t' M) →
      L.set Fx.none = L'.set Fx.none → M.set Fx.none = M'.set Fx.none →
      CDer Sg 𝓔 Ax (.eqLab b L' t t' M')
  -- 4.4
  | congFst {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k'} {t t' : CTm T Γ l (.lab (.prod k k'))} :
      CDer Sg 𝓔 Ax (.eqLab b L t t' (.prod M₁ M₂)) → CDer Sg 𝓔 Ax (.eqLab b L (.fst t) (.fst t') M₁)
  | congSnd {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k'} {t t' : CTm T Γ l (.lab (.prod k k'))} :
      CDer Sg 𝓔 Ax (.eqLab b L t t' (.prod M₁ M₂)) → CDer Sg 𝓔 Ax (.eqLab b L (.snd t) (.snd t') M₂)
  | congPair {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M₁ : LTyR T.parts Γ k}
      {M₂ : LTyR T.parts Γ k'} {t t' : CTm T Γ l (.lab k)} {s s' : CTm T Γ l (.lab k')} :
      CDer Sg 𝓔 Ax (.eqLab b L t t' M₁) → CDer Sg 𝓔 Ax (.eqLab b L s s' M₂) →
      CDer Sg 𝓔 Ax (.eqLab b L (.pair t s) (.pair t' s') (.prod M₁ M₂))
  | congLam {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T (A :: Γ)}
      {r r' : CTm T (A :: Γ) l .reg} (φ : Fx) : CDer Sg 𝓔 Ax (.eqReg b L.wk r r' P) →
      CDer Sg 𝓔 Ax (.eqLab b L (.lam r) (.lam r') (.arr A P φ))
  | congFix {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
      {M : LTyR T.parts Γ k'} {s s' : CTm T Γ l (.lab k)}
      {t t' : CTm T Γ (.prod k k') (.lab k')} :
      CDer Sg 𝓔 Ax (.eqLab b L s s' K) → CDer Sg 𝓔 Ax (.eqLab b (.prod K M) t t' M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.fix s t) (.fix s' t') M)
  | congSletLab {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l}
      {M : LTyR T.parts Γ k}
      {K : LTyR T.parts Γ k'} {t t' : CTm T Γ l (.lab k)} {s s' : CTm T Γ k (.lab k')} :
      CDer Sg 𝓔 Ax (.eqLab b L t t' M) → CDer Sg 𝓔 Ax (.eqLab b M s s' K) →
      CDer Sg 𝓔 Ax (.eqLab b L (.slet t s) (.slet t' s') K)
  | congApp {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T (A :: Γ)}
      {φ : Fx} {t t' : CTm T Γ l (.lab (.arr A))} :
      CDer Sg 𝓔 Ax (.eqLab b L t t' (.arr A P φ)) → (v : Tm S .pure Γ A) →
      CDer Sg 𝓔 Ax (.eqReg b L (.app t v) (.app t' v) (P.subst v))
  | congLet {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ A} {r r' : CTm T (A :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L.wk r r' (P.wk.and (Assn.eqTop v))) →
      CDer Sg 𝓔 Ax (.eqReg b L (.let_ v r) (.let_ v r') P)
  | congLetpair {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ}
      {v : Tm S .pure Γ (.prod A B)} {r r' : CTm T (B :: A :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L.wk.wk r r' (P.wk.wk.and (Assn.pairTop v))) →
      CDer Sg 𝓔 Ax (.eqReg b L (.letpair v r) (.letpair v r') P)
  | congOp {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {r r' : CTm T (S.etrg f :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L.wk r r' ((liftA T ((Sg.sp f).postAt v e)).star F.wk)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.op f v r) (.op f v r') ((liftA T ((Sg.sp f).preAt v e)).star F))
  | congOpFresh {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ}
      {r r' : CTm T (S.etrg f :: Γ) l .reg} : Sg.fresh f →
      CDer Sg 𝓔 Ax
        (.eqReg b L.wk r r' (((liftA T ((Sg.sp f).postAt v e)).star F.wk).and Assn.fresh)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.op f v r) (.op f v r') ((liftA T ((Sg.sp f).preAt v e)).star F))
  | congCase {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
      {v : Tm S .pure Γ (.sum A B)} {r₁ r₁' : CTm T (A :: Γ) l .reg}
      {r₂ r₂' : CTm T (B :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L.wk r₁ r₁' (P.wk.and (Assn.inlTop v))) →
      CDer Sg 𝓔 Ax (.eqReg b L.wk r₂ r₂' (P.wk.and (Assn.inrTop v))) →
      CDer Sg 𝓔 Ax (.eqReg b L (.case v r₁ r₂) (.case v r₁' r₂') P)
  | congSletReg {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {P : CAssn T Γ} {t t' : CTm T Γ l (.lab k)} {r r' : CTm T Γ k .reg} :
      CDer Sg 𝓔 Ax (.eqLab b L t t' M) → CDer Sg 𝓔 Ax (.eqReg b M r r' P) →
      CDer Sg 𝓔 Ax (.eqReg b L (.slet t r) (.slet t' r') P)
  -- 4.5
  | andBeta1 {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} :
      CDer Sg 𝓔 Ax (.lab .part L (.fst (.pair t s)) M) → CDer Sg 𝓔 Ax (.lab .part L t M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.fst (.pair t s)) t M)
  | andBeta2 {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k'}
      {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} :
      CDer Sg 𝓔 Ax (.lab .part L (.snd (.pair t s)) M) → CDer Sg 𝓔 Ax (.lab .part L s M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.snd (.pair t s)) s M)
  | andEta {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l}
      {M : LTyR T.parts Γ (.prod k k')}
      {t : CTm T Γ l (.lab (.prod k k'))} :
      CDer Sg 𝓔 Ax (.lab .part L (.pair (.fst t) (.snd t)) M) → CDer Sg 𝓔 Ax (.lab .part L t M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.pair (.fst t) (.snd t)) t M)
  | topEta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ .top}
      {t : CTm T Γ l (.lab .top)} :
      CDer Sg 𝓔 Ax (.lab .part L t M) → CDer Sg 𝓔 Ax (.lab .part L .top M) →
      CDer Sg 𝓔 Ax (.eqLab b L t .top M)
  | arrEta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {M : LTyR T.parts Γ (.arr A)} {t : CTm T Γ l (.lab (.arr A))} :
      CDer Sg 𝓔 Ax (.lab .part L (.lam (.app t.wk (.var .z))) M) → CDer Sg 𝓔 Ax (.lab .part L t M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.lam (.app t.wk (.var .z))) t M)
  | stoupBetaLab {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l}
      {M : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k')} {s : CTm T Γ k' (.lab k)} :
      CDer Sg 𝓔 Ax (.lab .part L (.slet t s) M) → CDer Sg 𝓔 Ax (.lab .part L (s.ssubst t) M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.slet t s) (s.ssubst t) M)
  | arrBeta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
      {A : S.Ty} {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A} :
      CDer Sg 𝓔 Ax (.reg .part L (.app (.lam r) v) P ε) →
      CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P)
  | letBeta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
      {A : S.Ty} {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A} :
      CDer Sg 𝓔 Ax (.reg .part L (.let_ v r) P ε) → CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (.let_ v r) (r.subst₁ v) P)
  | prodBeta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {r : CTm T (B :: A :: Γ) l .reg} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B} :
      CDer Sg 𝓔 Ax (.reg .part L (.letpair (.pair v w) r) P ε) →
      CDer Sg 𝓔 Ax (.reg .part L (r.subst₂ v w) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (.letpair (.pair v w) r) (r.subst₂ v w) P)
  | prodEta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {r : CTm T (.prod A B :: Γ) l .reg} {v : Tm S .pure Γ (.prod A B)} :
      CDer Sg 𝓔 Ax (.reg .part L (.letpair v (r.subst Subst.pair)) P ε) →
      CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) P)
  | sumBetaL {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : CTm T (A :: Γ) l .reg}
      {r₂ : CTm T (B :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.reg .part L (.case (.inl v) r₁ r₂) P ε) →
      CDer Sg 𝓔 Ax (.reg .part L (r₁.subst₁ v) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P)
  | sumBetaR {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : CTm T (A :: Γ) l .reg}
      {r₂ : CTm T (B :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.reg .part L (.case (.inr v) r₁ r₂) P ε) →
      CDer Sg 𝓔 Ax (.reg .part L (r₂.subst₁ v) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P)
  | sumEta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
      {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {r : CTm T (.sum A B :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.reg .part L
        (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) →
      CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L
        (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P)
  | stoupBetaReg {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {ε ε' : 𝓔.E Γ} {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg} :
      CDer Sg 𝓔 Ax (.reg .part L (.slet t r) P ε) → CDer Sg 𝓔 Ax (.reg .part L (r.ssubst t) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (.slet t r) (r.ssubst t) P)
  | zeroEta {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
      {r r' : CTm T Γ l .reg} (u : Tm S .pure Γ .zero) :
      CDer Sg 𝓔 Ax (.reg .part L r P ε) → CDer Sg 𝓔 Ax (.reg .part L r' P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L r r' P)
  /-- `rewrite`: `Γ ; P ⊢ v = w` gives `r[v/z] = r[w/z]` at `P` -/
  | rewrite {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
      {A : S.Ty} {v w : Tm S .pure Γ A} (r : CTm T (A :: Γ) l .reg) :
      (∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ v) P ε) → CDer Sg 𝓔 Ax (.reg .part L (r.subst₁ w) P ε') →
      CDer Sg 𝓔 Ax (.eqReg b L (r.subst₁ v) (r.subst₁ w) P)
  -- 4.6
  | fixBeta {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {s : CTm T Γ l (.lab k')} {t : CTm T Γ (.prod k' k) (.lab k)} :
      CDer Sg 𝓔 Ax (.lab .part L (.fix s t) M) →
      CDer Sg 𝓔 Ax (.lab .part L (t.ssubst (.pair s (.fix s t))) M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.fix s t) (t.ssubst (.pair s (.fix s t))) M)
  | fixNat {b : Bool} {Γ : Ctx S} {l k k' k'' : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {s : CTm T Γ l (.lab k'')} {u : CTm T Γ k'' (.lab k')}
      {t : CTm T Γ (.prod k' k) (.lab k)} :
      CDer Sg 𝓔 Ax (.lab .part L (.fix (u.ssubst s) t) M) →
      CDer Sg 𝓔 Ax (.lab .part L
        (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
        (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M)
  | fixDiag {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {s : CTm T Γ l (.lab k')} {t : CTm T Γ (.prod (.prod k' k) k) (.lab k)} :
      CDer Sg 𝓔 Ax (.lab .part L (.fix s (.fix .stoup t)) M) →
      CDer Sg 𝓔 Ax (.lab .part L (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) →
      CDer Sg 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
        (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M)
  /-- `fix-unique`: `≺` is well-founded, `s : K`, and the body goes from `M` at `n` to `K` or to `M` at a
  smaller `m` -/
  | fixUnique {b : Bool} {Γ : Ctx S} {l k k' : S.LTy} {L : LTyR T.parts Γ l} {O : S.Ty}
      {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {s : CTm T Γ l (.lab k)}
      {t : CTm T Γ (.prod k k') (.lab k')} {u : CTm T Γ l (.lab k')}
      (ρ : T.parts.ty O → T.parts.ty O → Prop)
      (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
      WellFounded ρ → CDer Sg 𝓔 Ax (.lab .part L s K) →
      CDer Sg 𝓔 Ax (.lab .part (.prod K.wk (M.lower ρ hρ)) t.wk M) →
      CDer Sg 𝓔 Ax (.eqLab b L u (t.ssubst (.pair s u)) M.ex) →
      CDer Sg 𝓔 Ax (.eqLab b L u (.fix s t) M.ex)
  -- 4.8
  | congInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r r' : CTm T (A :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L.wk r r' ((liftA T P).star F.wk)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.inhale A P r) (.inhale A P r') F)
  | congExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) →
      CDer Sg 𝓔 Ax (.eqReg b L.wk r r' (F.wk.and (Assn.eqTop e))) →
      CDer Sg 𝓔 Ax (.eqReg b L (.exhale A P r) (.exhale A P r') ((liftA T (P.subst e)).star F))
  | congObserve {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Functional) →
      CDer Sg 𝓔 Ax
        (.eqReg b L.wk r r' (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) →
      CDer Sg 𝓔 Ax (.eqReg b L (.observe A P r) (.observe A P r') ((liftA T (P.subst e)).star F))
  | congNew {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T (.base I.loc :: Γ) l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L.wk r r' (P.wk.and Assn.fresh)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.new r) (.new r') P)
  /-- `ghost-assn`, for `inhale`: an assertion is replaced by one with the same meaning -/
  | ghostAssnInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {ε : 𝓔.E Γ} {A : S.Ty}
      {P P' : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T (A :: Γ) l .reg) :
      (∀ γ, P.sat γ = P'.sat γ) → CDer Sg 𝓔 Ax (.reg .part L (.inhale A P r) F ε) →
      CDer Sg 𝓔 Ax (.eqReg b L (.inhale A P r) (.inhale A P' r) F)
  | ghostAssnExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {ε : 𝓔.E Γ} {A : S.Ty}
      {P P' : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T (A :: Γ) l .reg) :
      (∀ γ, P.sat γ = P'.sat γ) → CDer Sg 𝓔 Ax (.reg .part L (.exhale A P r) F ε) →
      CDer Sg 𝓔 Ax (.eqReg b L (.exhale A P r) (.exhale A P' r) F)
  | ghostAssnObserve {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {ε : 𝓔.E Γ}
      {A : S.Ty}
      {P P' : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T (A :: Γ) l .reg) :
      (∀ γ, P.sat γ = P'.sat γ) → CDer Sg 𝓔 Ax (.reg .part L (.observe A P r) F ε) →
      CDer Sg 𝓔 Ax (.eqReg b L (.observe A P r) (.observe A P' r) F)
  -- 4.12
  | congFork {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ}
      {F : CAssn T Γ}
      {φ : Fx} {c c' : CTm T Γ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) l .reg} :
      (∀ γ, Precise T.sem (P.at γ)) →
      CDer Sg 𝓔 Ax (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
        ((obsA T Γ Q.lv ∅).star P.assn)) →
      CDer Sg 𝓔 Ax (.eqReg b L.wk r r' ((handle (.var .z) Q.wk).star F.wk)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F))
  | congJoin {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {r r' : CTm T Γ l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L r r' (Q.assn.star F)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.join v r) (.join v r') ((handle v Q).star F))
  | congDetach {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.tid)} {r r' : CTm T Γ l .reg} :
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) → CDer Sg 𝓔 Ax (.eqReg b L r r' F) →
      CDer Sg 𝓔 Ax (.eqReg b L (.detach v r) (.detach v r') ((handle v Q).star F))
  | congNewlock {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {r r' : CTm T (.base T.lck :: Γ) l .reg} : (∀ γ, Precise T.sem (R.at γ)) →
      CDer Sg 𝓔 Ax
        (.eqReg b L.wk r r' ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.newlock R r) (.newlock R r') (R.assn.star F))
  | congAcquire {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CDer Sg 𝓔 Ax (.eqReg b L r r' ((((obsA T Γ m (insert R.lv O)).star R.assn).star
        (heldA x hx hx' v R)).star F)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.acquire v r) (.acquire v r')
        (((obsA T Γ m O).star (lockA x hx hx' v R)).star F))
  | congRelease {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      CDer Sg 𝓔 Ax
        (.eqReg b L r r' (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v R)).star F)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.release v r) (.release v r')
        ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v R)).star F))
  | congDestroy {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      CDer Sg 𝓔 Ax (.eqReg b L r r' (R.assn.star F)) →
      CDer Sg 𝓔 Ax (.eqReg b L (.destroy v r) (.destroy v r')
        ((lockA 1 one_pos (le_refl 1) v R).star F))
  /-- an instance of a law, with the typings of its two sides -/
  | law {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ}
      {ε ε' : 𝓔.E Γ} {Ty : CJudg T 𝓔 → Prop} : CLaw 𝓔 Ax Ty b L r r' P →
      (∀ j, Ty j → CDer Sg 𝓔 Ax j) →
      CDer Sg 𝓔 Ax (.reg .part L r P ε) →
      CDer Sg 𝓔 Ax (.reg .part L r' P ε') → CDer Sg 𝓔 Ax (.eqReg b L r r' P)

end Ref

end SSA
