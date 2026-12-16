module

public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Beta.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Axiom.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Effect.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Replace.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sim.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Par.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules, and soundness (note §3, §4; theory 6.2)

`Der Sg 𝓔 j`: the judgement `j` is derivable.  Entailment, equality of values and the side
conditions on assertions are premises in their semantic form.  A rule whose conclusion binds
a variable has the effect of its premise weakened (note 3.9).

The effect of a label is in its type, as its meaning (an `Fx`).  So the typing of a label term
has no effect, no rule composes the effects of two terms, and the rules that relate the effect
of a label to an effect of the algebra do it through `𝓔.fx`: `lam` gives the label the meaning of
the effect of its block, `app` asks that every predicate of the effect of the jump holds of the
effect of the label, and `thenReg` and `roInv` put the meaning of `δ` after the labels of the
stoup.  A typing premise that states the effect of a region alone has exits with the effect
`1` (note 3.9, 4.6, 4.10).

An equation does not depend on the effects of its label types (note 1.4): the rules `effEq`
and `effEqLab`.  So the typing premises of an equation rule are stated at one choice of the
effects.

The rule `par` (lab-assertions-par.md 1.2) is in the partial mode.  Its premises `r₁.Thr` and `r₂.Thr`
are semantic: the actions of the two regions are those of threads (`Ref/Par.lean`).  Its effect
has the generator `par`, of which no predicate holds.  `par` has no congruence rule.

`Der.sound`: every derivable judgement is valid.  Its hypotheses on the model: the machine is
equivariant and invents no name ((I8)); (W1), (W2); every specification is valid ((I2));
every region axiom is valid.  The last is (I3)–(I5) of theory 0.5: the heap rules, `commute`,
`commute-havoc` and `havoc-past` of the note are conditions on the model that are stated as the
validity of rules, so here they are instances of `ax` for a signature whose axioms contain them.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The rules of typing (note §3) and of equality (note §4). -/
inductive Der (Sg : Specs I) (𝓔 : EffAlg I) : Judg I 𝓔 → Prop
  | stoup {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} : Der Sg 𝓔 (.lab m L .stoup L)
  | fst {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k} {M₂ : LTyR I Γ k'} {t : RTm I Γ l (.lab (.prod k k'))} :
      Der Sg 𝓔 (.lab m L t (.prod M₁ M₂)) → Der Sg 𝓔 (.lab m L (.fst t) M₁)
  | snd {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k} {M₂ : LTyR I Γ k'} {t : RTm I Γ l (.lab (.prod k k'))} :
      Der Sg 𝓔 (.lab m L t (.prod M₁ M₂)) → Der Sg 𝓔 (.lab m L (.snd t) M₂)
  | pair {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k} {M₂ : LTyR I Γ k'} {t : RTm I Γ l (.lab k)} {s : RTm I Γ l (.lab k')} :
      Der Sg 𝓔 (.lab m L t M₁) → Der Sg 𝓔 (.lab m L s M₂) → Der Sg 𝓔 (.lab m L (.pair t s) (.prod M₁ M₂))
  | top {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} : Der Sg 𝓔 (.lab m L .top .top)
  /-- ⇒-intro.  The effect of the label is that of its block, and may mention the parameter. -/
  | lam {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)} :
      Der Sg 𝓔 (.reg m L.wk r P ε) → Der Sg 𝓔 (.lab m L (.lam r) (.arr A P (𝓔.fx ε)))
  /-- fix.  The effect of a label of the loop is in `M`; the body is checked against `M`
  assuming `M`. -/
  | fix {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {K : LTyR I Γ k} {M : LTyR I Γ k'} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')} :
      Der Sg 𝓔 (.lab .part L s K) → Der Sg 𝓔 (.lab .part (.prod K M) t M) →
      Der Sg 𝓔 (.lab .part L (.fix s t) M)
  | sletLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k} {K : LTyR I Γ k'} {t : RTm I Γ l (.lab k)} {s : RTm I Γ k (.lab k')} :
      Der Sg 𝓔 (.lab m L t M) → Der Sg 𝓔 (.lab m M s K) → Der Sg 𝓔 (.lab m L (.slet t s) K)
  /-- sub.  This is how the effect of a label is weakened: there is no `sub-effect` for a label
  term. -/
  | subLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M M' : LTyR I Γ k} {t : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab m L t M) → SubD M M' → Der Sg 𝓔 (.lab m L t M')
  | narrowLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {L' : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab m L t M) → SubD L' L → Der Sg 𝓔 (.lab m L' t M)
  | meet {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M M' : LTyR I Γ k} {t : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab m L t M) → Der Sg 𝓔 (.lab m L t M') → Der Sg 𝓔 (.lab m L t (M.meet M'))
  /-- ∃.  The effects of `M` are meanings, so the bound variable is not free in them. -/
  | exLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {k : S.LTy} {M : LTyR I (A :: Γ) k} {t : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab m L.wk t.wk M) → Der Sg 𝓔 (.lab m L t M.ex)
  | frameLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab m L t M) → (F : Assn I Γ) → Der Sg 𝓔 (.lab m (L.star F) t (M.star F))
  /-- eq-effect for a label term.  "`M₀` is `M` with other effects" is `M₀.set Fx.none = M.set Fx.none`:
  the two are the same once the effect of every label is replaced by one effect. -/
  | eqEffectLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M₀ M : LTyR I Γ k} {t t' : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab m L t M₀) → M₀.set Fx.none = M.set Fx.none → Der Sg 𝓔 (.eqLab L t t' M) →
      Der Sg 𝓔 (.lab .part L t' M) → Der Sg 𝓔 (.lab m L t M)
  /-- then, for a label term. -/
  | thenLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab m L t M) → (φ : Fx) → Der Sg 𝓔 (.lab m (L.seq φ) t (M.seq φ))
  | forgetLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.lab .tot L t M) → Der Sg 𝓔 (.lab .part L t M)
  | fixTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {O : S.Ty} {K : LTyR I Γ k} {M : LTyR I (O :: Γ) k'} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
      (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
      WellFounded ρ → Der Sg 𝓔 (.lab .tot L s K) →
      Der Sg 𝓔 (.lab .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) →
      Der Sg 𝓔 (.lab .tot L (.fix s t) M.ex)
  /-- jump.  The effect of the jump is that of the label: every predicate of `ε` holds of `φ`. -/
  | app {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {φ : Fx} {t : RTm I Γ l (.lab (.arr A))} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.lab m L t (.arr A P φ)) → (v : Tm S .pure Γ A) → φ.le (𝓔.fx ε) →
      Der Sg 𝓔 (.reg m L (.app t v) (P.subst v) ε)
  | let_ {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I Γ} {v : Tm S .pure Γ A} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) → Der Sg 𝓔 (.reg m L (.let_ v r) P ε)
  | letpair {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ} {v : Tm S .pure Γ (.prod A B)} {r : RTm I (B :: A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) →
      Der Sg 𝓔 (.reg m L (.letpair v r) P ε)
  | op {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : Assn I Γ} {r : RTm I (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L.wk r (((Sg.sp f).postAt v e).star F.wk) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg m L (.op f v r) (((Sg.sp f).preAt v e).star F) (𝓔.seq (𝓔.act f v) ε))
  | opFresh {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : Assn I Γ} {r : RTm I (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Sg.fresh f → Der Sg 𝓔 (.reg m L.wk r ((((Sg.sp f).postAt v e).star F.wk).and Assn.fresh) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg m L (.op f v r) (((Sg.sp f).preAt v e).star F) (𝓔.seq (𝓔.act f v) ε))
  | case {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ} {v : Tm S .pure Γ (.sum A B)} {r₁ : RTm I (A :: Γ) l .reg} {r₂ : RTm I (B :: Γ) l .reg} {ε ε' : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg m L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε')) →
      Der Sg 𝓔 (.reg m L (.case v r₁ r₂) P (𝓔.join ε ε'))
  | abort {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} (v : Tm S .pure Γ .zero) : Der Sg 𝓔 (.reg m L (.abort v) P 𝓔.one)
  | sletReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {P : Assn I Γ} {t : RTm I Γ l (.lab k)} {r : RTm I Γ k .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.lab m L t M) → Der Sg 𝓔 (.reg m M r P ε) → Der Sg 𝓔 (.reg m L (.slet t r) P ε)
  | conseq {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → P'.Entails P → Der Sg 𝓔 (.reg m L r P' ε)
  | narrowReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {L' : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → SubD L' L → Der Sg 𝓔 (.reg m L' r P ε)
  | or {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → Der Sg 𝓔 (.reg m L r P' ε) → Der Sg 𝓔 (.reg m L r (P.or P') ε)
  | exReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L.wk r.wk P (𝓔.wk ε)) → Der Sg 𝓔 (.reg m L r P.ex ε)
  | bot {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg} : Der Sg 𝓔 (.reg m L r .bot 𝓔.one)
  | frameReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → (F : Assn I Γ) → Der Sg 𝓔 (.reg m (L.star F) r (P.star F) ε)
  | inhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg .part L.wk r (P.star F.wk) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg .part L (.inhale A P r) F (𝓔.seq 𝓔.inhale ε))
  | exhale {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) → Der Sg 𝓔 (.reg m L.wk r (F.wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg m L (.exhale A P r) ((P.subst e).star F) (𝓔.seq 𝓔.exhale ε))
  | observe {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Functional) →
      Der Sg 𝓔 (.reg m L.wk r (((P.subst e).star F).wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg m L (.observe A P r) ((P.subst e).star F) (𝓔.seq 𝓔.observe ε))
  | new {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I (.base I.loc :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L.wk r (P.wk.and Assn.fresh) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg m L (.new r) P (𝓔.seq 𝓔.new ε))
  | par {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg} {r : RTm I (B :: A :: Γ) l .reg} {ε₁ ε₂ ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg .part (.arr A Q₁ Fx.one) r₁ P₁ ε₁) → Der Sg 𝓔 (.reg .part (.arr B Q₂ Fx.one) r₂ P₂ ε₂) →
      r₁.Thr → r₂.Thr →
      Der Sg 𝓔 (.reg .part L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) (𝓔.wk (𝓔.wk ε))) →
      Der Sg 𝓔 (.reg .part L (.par r₁ r₂ r) ((P₁.star P₂).star F) (𝓔.seq 𝓔.par (𝓔.seq (𝓔.seq ε₁ ε₂) ε)))
  | subEffectReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg} {ε ε' : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → 𝓔.le P ε ε' → Der Sg 𝓔 (.reg m L r P ε')
  | eqEffectReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} {ε₀ ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε₀) → Der Sg 𝓔 (.eqReg L r r' P) → Der Sg 𝓔 (.reg .part L r' P ε) → Der Sg 𝓔 (.reg m L r P ε)
  /-- then, for a region: a region typed with exits that do `L` can be used where `δ` is done
  after them. -/
  | thenReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → (δ : 𝓔.E Γ) →
      Der Sg 𝓔 (.reg m (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  /-- ro-inv.  `ro(ε)` is about the labels that `r` reaches as well; `δ` is what is done after. -/
  | roInv {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg m L r P ε) → 𝓔.pred .ro ε → (F' F : Assn I Γ) → (δ : 𝓔.E Γ) →
      Der Sg 𝓔 (.reg m (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) (𝓔.seq ε δ))
  | forgetReg {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} : Der Sg 𝓔 (.reg .tot L r P ε) → Der Sg 𝓔 (.reg .part L r P ε)
  | inhaleTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      P.Avail → Der Sg 𝓔 (.reg .tot L.wk r (P.star F.wk) (𝓔.wk ε)) →
      Der Sg 𝓔 (.reg .tot L (.inhale A P r) F (𝓔.seq 𝓔.inhale ε))
  | refillTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I (A :: Γ)} {Q : Assn I (B :: A :: Γ)} {F : Assn I Γ} {r : RTm I (B :: A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) → Assn.Room P Q →
      Der Sg 𝓔 (.reg .tot L.wk.wk r ((Q.star F.wk.wk).and (Assn.eqTop e).wk) (𝓔.wk (𝓔.wk ε))) →
      Der Sg 𝓔 (.reg .tot L (.exhale A P (.inhale B Q r)) ((P.subst e).star F)
        (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.inhale ε)))
  | newInhaleTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: .base I.loc :: Γ)} {F : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Assn.AvailNu P →
      Der Sg 𝓔 (.reg .tot L.wk.wk r ((P.star F.wk.wk).and (Assn.fresh (Γ := Γ) (A := .base I.loc)).wk)
        (𝓔.wk (𝓔.wk ε))) →
      Der Sg 𝓔 (.reg .tot L (.new (.inhale A P r)) F (𝓔.seq 𝓔.new (𝓔.seq 𝓔.inhale ε)))
  | reflReg {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} : Der Sg 𝓔 (.reg .part L r P ε) → Der Sg 𝓔 (.eqReg L r r P)
  | symmReg {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} : Der Sg 𝓔 (.eqReg L r r' P) → Der Sg 𝓔 (.eqReg L r' r P)
  | transReg {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r r' r'' : RTm I Γ l .reg} :
      Der Sg 𝓔 (.eqReg L r r' P) → Der Sg 𝓔 (.eqReg L r' r'' P) → Der Sg 𝓔 (.eqReg L r r'' P)
  | conseqEq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {r r' : RTm I Γ l .reg} :
      Der Sg 𝓔 (.eqReg L r r' P) → P'.Entails P → Der Sg 𝓔 (.eqReg L r r' P')
  | narrowEq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {L' : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} :
      Der Sg 𝓔 (.eqReg L r r' P) → SubD L' L → Der Sg 𝓔 (.eqReg L' r r' P)
  | orEq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {r r' : RTm I Γ l .reg} :
      Der Sg 𝓔 (.eqReg L r r' P) → Der Sg 𝓔 (.eqReg L r r' P') → Der Sg 𝓔 (.eqReg L r r' (P.or P'))
  | exEq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {r r' : RTm I Γ l .reg} :
      Der Sg 𝓔 (.eqReg L.wk r.wk r'.wk P) → Der Sg 𝓔 (.eqReg L r r' P.ex)
  | botEq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} (r r' : RTm I Γ l .reg) : Der Sg 𝓔 (.eqReg L r r' .bot)
  | frameEq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} :
      Der Sg 𝓔 (.eqReg L r r' P) → (F : Assn I Γ) → Der Sg 𝓔 (.eqReg (L.star F) r r' (P.star F))
  /-- An equation between regions does not depend on the effects of its label type (note 1.4). -/
  | effEq {Γ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} :
      Der Sg 𝓔 (.eqReg L r r' P) → L.set Fx.none = L'.set Fx.none → Der Sg 𝓔 (.eqReg L' r r' P)
  | reflLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)} : Der Sg 𝓔 (.lab .part L t M) → Der Sg 𝓔 (.eqLab L t t M)
  | symmLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t t' : RTm I Γ l (.lab k)} : Der Sg 𝓔 (.eqLab L t t' M) → Der Sg 𝓔 (.eqLab L t' t M)
  | transLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t t' t'' : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.eqLab L t t' M) → Der Sg 𝓔 (.eqLab L t' t'' M) → Der Sg 𝓔 (.eqLab L t t'' M)
  | subEq {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M M' : LTyR I Γ k} {t t' : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.eqLab L t t' M) → SubD M M' → Der Sg 𝓔 (.eqLab L t t' M')
  | narrowEqLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {L' : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t t' : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.eqLab L t t' M) → SubD L' L → Der Sg 𝓔 (.eqLab L' t t' M)
  | frameEqLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {t t' : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.eqLab L t t' M) → (F : Assn I Γ) → Der Sg 𝓔 (.eqLab (L.star F) t t' (M.star F))
  /-- An equation between label terms does not depend on the effects of its label types (note
  1.4). -/
  | effEqLab {Γ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {k : S.LTy} {M M' : LTyR I Γ k} {t t' : RTm I Γ l (.lab k)} :
      Der Sg 𝓔 (.eqLab L t t' M) → L.set Fx.none = L'.set Fx.none → M.set Fx.none = M'.set Fx.none →
      Der Sg 𝓔 (.eqLab L' t t' M')
  | congFst {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k} {M₂ : LTyR I Γ k'} {t t' : RTm I Γ l (.lab (.prod k k'))} :
      Der Sg 𝓔 (.eqLab L t t' (.prod M₁ M₂)) → Der Sg 𝓔 (.eqLab L (.fst t) (.fst t') M₁)
  | congSnd {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k} {M₂ : LTyR I Γ k'} {t t' : RTm I Γ l (.lab (.prod k k'))} :
      Der Sg 𝓔 (.eqLab L t t' (.prod M₁ M₂)) → Der Sg 𝓔 (.eqLab L (.snd t) (.snd t') M₂)
  | congPair {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k} {M₂ : LTyR I Γ k'} {t t' : RTm I Γ l (.lab k)} {s s' : RTm I Γ l (.lab k')} :
      Der Sg 𝓔 (.eqLab L t t' M₁) → Der Sg 𝓔 (.eqLab L s s' M₂) →
      Der Sg 𝓔 (.eqLab L (.pair t s) (.pair t' s') (.prod M₁ M₂))
  | congLam {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {φ : Fx} {r r' : RTm I (A :: Γ) l .reg} :
      Der Sg 𝓔 (.eqReg L.wk r r' P) → Der Sg 𝓔 (.eqLab L (.lam r) (.lam r') (.arr A P φ))
  | congFix {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {K : LTyR I Γ k} {M : LTyR I Γ k'} {s s' : RTm I Γ l (.lab k)} {t t' : RTm I Γ (.prod k k') (.lab k')} :
      Der Sg 𝓔 (.eqLab L s s' K) → Der Sg 𝓔 (.eqLab (.prod K M) t t' M) →
      Der Sg 𝓔 (.eqLab L (.fix s t) (.fix s' t') M)
  | congSletLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k} {K : LTyR I Γ k'} {t t' : RTm I Γ l (.lab k)} {s s' : RTm I Γ k (.lab k')} :
      Der Sg 𝓔 (.eqLab L t t' M) → Der Sg 𝓔 (.eqLab M s s' K) →
      Der Sg 𝓔 (.eqLab L (.slet t s) (.slet t' s') K)
  | congApp {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {φ : Fx} {t t' : RTm I Γ l (.lab (.arr A))} {v v' : Tm S .pure Γ A} :
      Der Sg 𝓔 (.eqLab L t t' (.arr A P φ)) → I.ValEq v v' →
      Der Sg 𝓔 (.eqReg L (.app t v) (.app t' v') (P.subst v))
  | congLet {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I Γ} {v v' : Tm S .pure Γ A} {r r' : RTm I (A :: Γ) l .reg} :
      I.ValEq v v' → Der Sg 𝓔 (.eqReg L.wk r r' (P.wk.and (Assn.eqTop v))) →
      Der Sg 𝓔 (.eqReg L (.let_ v r) (.let_ v' r') P)
  | congLetpair {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ} {v v' : Tm S .pure Γ (.prod A B)} {r r' : RTm I (B :: A :: Γ) l .reg} :
      I.ValEq v v' → Der Sg 𝓔 (.eqReg L.wk.wk r r' (P.wk.wk.and (Assn.pairTop v))) →
      Der Sg 𝓔 (.eqReg L (.letpair v r) (.letpair v' r') P)
  | congOp {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {f : S.EOp} {v v' : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ (Sg.sp f).G) {F : Assn I Γ} {r r' : RTm I (S.etrg f :: Γ) l .reg} :
      I.ValEq v v' → Der Sg 𝓔 (.eqReg L.wk r r' (((Sg.sp f).postAt v e).star F.wk)) →
      Der Sg 𝓔 (.eqReg L (.op f v r) (.op f v' r') (((Sg.sp f).preAt v e).star F))
  | congCase {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ} {v v' : Tm S .pure Γ (.sum A B)} {r₁ r₁' : RTm I (A :: Γ) l .reg} {r₂ r₂' : RTm I (B :: Γ) l .reg} :
      I.ValEq v v' → Der Sg 𝓔 (.eqReg L.wk r₁ r₁' (P.wk.and (Assn.inlTop v))) →
      Der Sg 𝓔 (.eqReg L.wk r₂ r₂' (P.wk.and (Assn.inrTop v))) →
      Der Sg 𝓔 (.eqReg L (.case v r₁ r₂) (.case v' r₁' r₂') P)
  | congSletReg {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k} {P : Assn I Γ} {t t' : RTm I Γ l (.lab k)} {r r' : RTm I Γ k .reg} :
      Der Sg 𝓔 (.eqLab L t t' M) → Der Sg 𝓔 (.eqReg M r r' P) →
      Der Sg 𝓔 (.eqReg L (.slet t r) (.slet t' r') P)
  | congInhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} {r r' : RTm I (A :: Γ) l .reg} :
      Der Sg 𝓔 (.eqReg L.wk r r' (P.star F.wk)) →
      Der Sg 𝓔 (.eqReg L (.inhale A P r) (.inhale A P r') F)
  | congExhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} {r r' : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) → Der Sg 𝓔 (.eqReg L.wk r r' (F.wk.and (Assn.eqTop e))) →
      Der Sg 𝓔 (.eqReg L (.exhale A P r) (.exhale A P r') ((P.subst e).star F))
  | congObserve {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} {r r' : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Functional) →
      Der Sg 𝓔 (.eqReg L.wk r r' (((P.subst e).star F).wk.and (Assn.eqTop e))) →
      Der Sg 𝓔 (.eqReg L (.observe A P r) (.observe A P r') ((P.subst e).star F))
  | congNew {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I (.base I.loc :: Γ) l .reg} :
      Der Sg 𝓔 (.eqReg L.wk r r' (P.wk.and Assn.fresh)) → Der Sg 𝓔 (.eqReg L (.new r) (.new r') P)
  | andBeta1 {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)} {s : RTm I Γ l (.lab k')} :
      Der Sg 𝓔 (.lab .part L (.fst (.pair t s)) M) → Der Sg 𝓔 (.lab .part L (t) M) →
      Der Sg 𝓔 (.eqLab L (.fst (.pair t s)) (t) M)
  | andBeta2 {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k'} {t : RTm I Γ l (.lab k)} {s : RTm I Γ l (.lab k')} :
      Der Sg 𝓔 (.lab .part L (.snd (.pair t s)) M) → Der Sg 𝓔 (.lab .part L (s) M) →
      Der Sg 𝓔 (.eqLab L (.snd (.pair t s)) (s) M)
  | andEta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ (.prod k k')} {t : RTm I Γ l (.lab (.prod k k'))} :
      Der Sg 𝓔 (.lab .part L (.pair (.fst t) (.snd t)) M) → Der Sg 𝓔 (.lab .part L (t) M) →
      Der Sg 𝓔 (.eqLab L (.pair (.fst t) (.snd t)) (t) M)
  | topEta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l}  {M : LTyR I Γ .top} {t : RTm I Γ l (.lab .top)} :
      Der Sg 𝓔 (.lab .part L (t) M) → Der Sg 𝓔 (.lab .part L (.top) M) →
      Der Sg 𝓔 (.eqLab L (t) (.top) M)
  | arrEta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {M : LTyR I Γ (.arr A)} {t : RTm I Γ l (.lab (.arr A))} :
      Der Sg 𝓔 (.lab .part L (.lam (.app t.wk (.var .z))) M) → Der Sg 𝓔 (.lab .part L (t) M) →
      Der Sg 𝓔 (.eqLab L (.lam (.app t.wk (.var .z))) (t) M)
  | stoupBetaLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k')} {s : RTm I Γ k' (.lab k)} :
      Der Sg 𝓔 (.lab .part L (.slet t s) M) → Der Sg 𝓔 (.lab .part L (s.ssubst t) M) →
      Der Sg 𝓔 (.eqLab L (.slet t s) (s.ssubst t) M)
  | arrBeta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A : S.Ty} {r : RTm I (A :: Γ) l .reg} {v : Tm S .pure Γ A} :
      Der Sg 𝓔 (.reg .part L (.app (.lam r) v) P ε) → Der Sg 𝓔 (.reg .part L (r.subst₁ v) P ε') →
      Der Sg 𝓔 (.eqReg L (.app (.lam r) v) (r.subst₁ v) P)
  | letBeta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A : S.Ty} {r : RTm I (A :: Γ) l .reg} {v : Tm S .pure Γ A} :
      Der Sg 𝓔 (.reg .part L (.let_ v r) P ε) → Der Sg 𝓔 (.reg .part L (r.subst₁ v) P ε') →
      Der Sg 𝓔 (.eqReg L (.let_ v r) (r.subst₁ v) P)
  | prodBeta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A B : S.Ty} {r : RTm I (B :: A :: Γ) l .reg} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B} :
      Der Sg 𝓔 (.reg .part L (.letpair (.pair v w) r) P ε) → Der Sg 𝓔 (.reg .part L (r.subst₂ v w) P ε') →
      Der Sg 𝓔 (.eqReg L (.letpair (.pair v w) r) (r.subst₂ v w) P)
  | prodEta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A B : S.Ty} {r : RTm I (.prod A B :: Γ) l .reg} {v : Tm S .pure Γ (.prod A B)} :
      Der Sg 𝓔 (.reg .part L (.letpair v (r.subst Subst.pair)) P ε) → Der Sg 𝓔 (.reg .part L (r.subst₁ v) P ε') →
      Der Sg 𝓔 (.eqReg L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) P)
  | sumBetaL {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : RTm I (A :: Γ) l .reg} {r₂ : RTm I (B :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.case (.inl v) r₁ r₂) P ε) → Der Sg 𝓔 (.reg .part L (r₁.subst₁ v) P ε') →
      Der Sg 𝓔 (.eqReg L (.case (.inl v) r₁ r₂) (r₁.subst₁ v) P)
  | sumBetaR {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : RTm I (A :: Γ) l .reg} {r₂ : RTm I (B :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.case (.inr v) r₁ r₂) P ε) → Der Sg 𝓔 (.reg .part L (r₂.subst₁ v) P ε') →
      Der Sg 𝓔 (.eqReg L (.case (.inr v) r₁ r₂) (r₂.subst₁ v) P)
  | sumEta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {r : RTm I (.sum A B :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) → Der Sg 𝓔 (.reg .part L (r.subst₁ v) P ε') →
      Der Sg 𝓔 (.eqReg L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P)
  | stoupBetaReg {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {k : S.LTy} {t : RTm I Γ l (.lab k)} {r : RTm I Γ k .reg} :
      Der Sg 𝓔 (.reg .part L (.slet t r) P ε) → Der Sg 𝓔 (.reg .part L (r.ssubst t) P ε') →
      Der Sg 𝓔 (.eqReg L (.slet t r) (r.ssubst t) P)
  | zeroEta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {r r' : RTm I Γ l .reg} (u : Tm S .pure Γ .zero) :
      Der Sg 𝓔 (.reg .part L r P ε) → Der Sg 𝓔 (.reg .part L r' P ε') → Der Sg 𝓔 (.eqReg L r r' P)
  | rewrite {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε ε' : 𝓔.E Γ} {A : S.Ty} {v w : Tm S .pure Γ A} (r : RTm I (A :: Γ) l .reg) :
      (∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      Der Sg 𝓔 (.reg .part L (r.subst₁ v) P ε) → Der Sg 𝓔 (.reg .part L (r.subst₁ w) P ε') →
      Der Sg 𝓔 (.eqReg L (r.subst₁ v) (r.subst₁ w) P)
  | fixBeta {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k} {s : RTm I Γ l (.lab k')} {t : RTm I Γ (.prod k' k) (.lab k)} :
      Der Sg 𝓔 (.lab .part L (.fix s t) M) → Der Sg 𝓔 (.lab .part L (t.ssubst (.pair s (.fix s t))) M) →
      Der Sg 𝓔 (.eqLab L (.fix s t) (t.ssubst (.pair s (.fix s t))) M)
  | fixNat {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' k'' : S.LTy} {M : LTyR I Γ k} {s : RTm I Γ l (.lab k'')} {u : RTm I Γ k'' (.lab k')} {t : RTm I Γ (.prod k' k) (.lab k)} :
      Der Sg 𝓔 (.lab .part L (.fix (u.ssubst s) t) M) → Der Sg 𝓔 (.lab .part L (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) →
      Der Sg 𝓔 (.eqLab L (.fix (u.ssubst s) t) (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M)
  | fixDiag {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k} {s : RTm I Γ l (.lab k')} {t : RTm I Γ (.prod (.prod k' k) k) (.lab k)} :
      Der Sg 𝓔 (.lab .part L (.fix s (.fix .stoup t)) M) → Der Sg 𝓔 (.lab .part L (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) →
      Der Sg 𝓔 (.eqLab L (.fix s (.fix .stoup t)) (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M)
  | fixUnique {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {O : S.Ty} {K : LTyR I Γ k} {M : LTyR I (O :: Γ) k'} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')} {u : RTm I Γ l (.lab k')}
      (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
      WellFounded ρ → Der Sg 𝓔 (.lab .part (.prod K.wk (M.lower ρ hρ)) t.wk M) →
      Der Sg 𝓔 (.lab .part L (.fix s t) M.ex) →
      Der Sg 𝓔 (.eqLab L u (t.ssubst (.pair s u)) M.ex) → Der Sg 𝓔 (.eqLab L u (.fix s t) M.ex)
  | observeLaw {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ} (e : Tm S .pure Γ A) (r : RTm I (A :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Functional) → R.Entails ((P.subst e).star .top) →
      Der Sg 𝓔 (.reg .part L (.observe A P r) (R) ε) → Der Sg 𝓔 (.reg .part L (r.subst₁ e) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.observe A P r) (r.subst₁ e) (R))
  | exhaleWeaken {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P P' : Assn I (A :: Γ)} {F : Assn I Γ} (e : Tm S .pure Γ A) (r : RTm I (A :: Γ) l .reg) :
      P.Entails P' → (∀ γ, (P'.fam γ).Determinate) →
      Der Sg 𝓔 (.reg .part L (.exhale A P' r) ((P.subst e).star F) ε) → Der Sg 𝓔 (.reg .part L (.exhale A P r) ((P.subst e).star F) ε') →
      Der Sg 𝓔 (.eqReg L (.exhale A P' r) (.exhale A P r) ((P.subst e).star F))
  | exhaleInhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {P F : Assn I Γ} (r : RTm I Γ l .reg) :
      (∀ γ, (P.sat γ).Subsingleton) →
      Der Sg 𝓔 (.reg .part L (RTm.havoc P r) (P.star F) ε) → Der Sg 𝓔 (.reg .part L (r) (P.star F) ε') →
      Der Sg 𝓔 (.eqReg L (RTm.havoc P r) (r) (P.star F))
  | newDiscard {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {P : Assn I Γ} (r : RTm I Γ l .reg) :
      Der Sg 𝓔 (.reg .part L (.new r.wk) (P) ε) → Der Sg 𝓔 (.reg .part L (r) (P) ε') →
      Der Sg 𝓔 (.eqReg L (.new r.wk) (r) (P))
  | inhaleInhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A B : S.Ty} {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)} {R : Assn I Γ} {r : RTm I (B :: A :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r)) (R) ε) → Der Sg 𝓔 (.reg .part L (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r)) (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) (R))
  | exhaleExhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A B : S.Ty} {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)} {R : Assn I Γ} {r : RTm I (B :: A :: Γ) l .reg} :
      (∀ γ, (P.fam γ).Determinate) → (∀ γ, (Q.fam γ).Determinate) →
      Der Sg 𝓔 (.reg .part L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r)) (R) ε) → Der Sg 𝓔 (.reg .part L (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r)) (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) (R))
  | newCommOp {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {R : Assn I Γ} {r : RTm I (S.etrg f :: .base I.loc :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.new (.op f v.wk r)) (R) ε) → Der Sg 𝓔 (.reg .part L (.op f v (.new (r.ren Ren.swap))) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) (R))
  | newCommInhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.new (.inhale A (P.ren Ren.wk.lift) r)) (R) ε) → Der Sg 𝓔 (.reg .part L (.inhale A P (.new (r.ren Ren.swap))) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) (R))
  | newCommExhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.new (.exhale A (P.ren Ren.wk.lift) r)) (R) ε) → Der Sg 𝓔 (.reg .part L (.exhale A P (.new (r.ren Ren.swap))) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) (R))
  | newCommObserve {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.new (.observe A (P.ren Ren.wk.lift) r)) (R) ε) → Der Sg 𝓔 (.reg .part L (.observe A P (.new (r.ren Ren.swap))) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.new (.observe A (P.ren Ren.wk.lift) r)) (.observe A P (.new (r.ren Ren.swap))) (R))
  | newCommNew {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {R : Assn I Γ} {r : RTm I (.base I.loc :: .base I.loc :: Γ) l .reg} :
      Der Sg 𝓔 (.reg .part L (.new (.new r)) (R) ε) → Der Sg 𝓔 (.reg .part L (.new (.new (r.ren Ren.swap))) (R) ε') →
      Der Sg 𝓔 (.eqReg L (.new (.new r)) (.new (.new (r.ren Ren.swap))) (R))
  | ghostAssnInhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P P' : Assn I (A :: Γ)} {F : Assn I Γ} (r : RTm I (A :: Γ) l .reg) :
      (∀ γ, P.sat γ = P'.sat γ) → Der Sg 𝓔 (.reg .part L (.inhale A P r) F ε) →
      Der Sg 𝓔 (.eqReg L (.inhale A P r) (.inhale A P' r) F)
  | ghostAssnExhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P P' : Assn I (A :: Γ)} {F : Assn I Γ} (r : RTm I (A :: Γ) l .reg) :
      (∀ γ, P.sat γ = P'.sat γ) → Der Sg 𝓔 (.reg .part L (.exhale A P r) F ε) →
      Der Sg 𝓔 (.eqReg L (.exhale A P r) (.exhale A P' r) F)
  | ghostAssnObserve {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P P' : Assn I (A :: Γ)} {F : Assn I Γ} (r : RTm I (A :: Γ) l .reg) :
      (∀ γ, P.sat γ = P'.sat γ) → Der Sg 𝓔 (.reg .part L (.observe A P r) F ε) →
      Der Sg 𝓔 (.eqReg L (.observe A P r) (.observe A P' r) F)
  | inhaleExhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ} (r : RTm I Γ l .reg) :
      P.Avail → (∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) →
      Der Sg 𝓔 (.reg .part L (.inhale A P (.exhale .unit P.wk r.wk.wk)) (F) ε) → Der Sg 𝓔 (.reg .part L (r) (F) ε') →
      Der Sg 𝓔 (.eqReg L (.inhale A P (.exhale .unit P.wk r.wk.wk)) (r) (F))
  | newInhaleExhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: .base I.loc :: Γ)} {F : Assn I Γ} (r : RTm I Γ l .reg) :
      P.AvailNu → (∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) →
      Der Sg 𝓔 (.reg .part L (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) (F) ε) → Der Sg 𝓔 (.reg .part L (r) (F) ε') →
      Der Sg 𝓔 (.eqReg L (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) (r) (F))
  | newInhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {P : Assn I Γ} (r : RTm I (.base I.loc :: Γ) l .reg) :
      Function.Surjective I.ofName →
      Der Sg 𝓔 (.reg .part L (.new r) (P) ε) → Der Sg 𝓔 (.reg .part L (.inhale (.base I.loc) Assn.emp r) (P) ε') →
      Der Sg 𝓔 (.eqReg L (.new r) (.inhale (.base I.loc) Assn.emp r) (P))
  | havocIdem {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {Q R : Assn I Γ} {r : RTm I Γ l .reg} :
      (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      Der Sg 𝓔 (.reg .part L (RTm.havoc Q (RTm.havoc Q r)) (R) ε) → Der Sg 𝓔 (.reg .part L (RTm.havoc Q r) (R) ε') →
      Der Sg 𝓔 (.eqReg L (RTm.havoc Q (RTm.havoc Q r)) (RTm.havoc Q r) (R))
  | havocAbsorb {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {ε ε' : 𝓔.E Γ} {Q Q' R : Assn I Γ} {r : RTm I Γ l .reg} :
      Q'.Entails Q → (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      Der Sg 𝓔 (.reg .part L (RTm.havoc Q' (RTm.havoc Q r)) (R) ε) → Der Sg 𝓔 (.reg .part L (RTm.havoc Q r) (R) ε') →
      Der Sg 𝓔 (.eqReg L (RTm.havoc Q' (RTm.havoc Q r)) (RTm.havoc Q r) (R))
  | ax {Γ₀ Γ : Ctx S} {l : S.LTy} {L₀ : LTyR I Γ₀ l} {r r' : RTm I Γ₀ l .reg} {P₀ : Assn I Γ₀} (σ : Subst Γ₀ Γ) (F : Assn I Γ) :
      Sg.ax L₀ r r' P₀ →
      Der Sg 𝓔 (.eqReg ((L₀.substS σ).star F) (r.subst σ) (r'.subst σ) ((P₀.substS σ).star F))
  /-- discard.  The exit of `c` has the effect `1`: `ε₀` is the effect of `c` alone. -/
  | discard {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I Γ} {Q : Assn I (A :: Γ)} {c : RTm I Γ (.arr A) .reg} {ε₀ ε ε' : 𝓔.E Γ} (r : RTm I Γ l .reg) :
      Der Sg 𝓔 (.reg .tot (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      Der Sg 𝓔 (.reg .part L (.slet (.lam r.wk) c) P ε) → Der Sg 𝓔 (.reg .part L r P ε') →
      Der Sg 𝓔 (.eqReg L (.slet (.lam r.wk) c) r P)
  | duplicate {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I Γ} {Q : Assn I (A :: Γ)} {c : RTm I Γ (.arr A) .reg} {ε₀ ε ε' : 𝓔.E Γ} (r : RTm I (A :: A :: Γ) l .reg) :
      Der Sg 𝓔 (.reg .part (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      Der Sg 𝓔 (.reg .part L (.slet (.lam (.slet (.lam r) c.wk)) c) P ε) →
      Der Sg 𝓔 (.reg .part L (.slet (.lam (r.subst₁ (.var .z))) c) P ε') →
      Der Sg 𝓔 (.eqReg L (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P)
  | commuteRo {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)} {c₁ : RTm I Γ (.arr A) .reg} {c₂ : RTm I Γ (.arr B) .reg} {ε₁ ε₂ ε ε' : 𝓔.E Γ} (r : RTm I (B :: A :: Γ) l .reg) :
      Der Sg 𝓔 (.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁) → 𝓔.pred .ro ε₁ → Der Sg 𝓔 (.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂) → 𝓔.pred .ro ε₂ →
      Der Sg 𝓔 (.reg .part L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P ε) →
      Der Sg 𝓔 (.reg .part L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P ε') →
      Der Sg 𝓔 (.eqReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P)
  /-- det.  The stoup is any `L`: the premises say that the labels reached are `nb`, or `det`, as
  well. -/
  | det {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r r' : RTm I Γ l .reg} {ε ε' : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg .part L r P ε) → 𝓔.pred .nb ε → Der Sg 𝓔 (.reg .part L r' P ε') → 𝓔.pred .det ε' →
      Der Sg 𝓔 (.eqReg L (RTm.choice r r') r' P) → Der Sg 𝓔 (.eqReg L r r' P)
  | replace {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P F : Assn I Γ} {Q : Assn I (A :: .base I.loc :: Γ)} {c : RTm I Γ (.arr A) .reg} {ε₀ ε ε' : 𝓔.E Γ} (r : RTm I (A :: Γ) l .reg) :
      Der Sg 𝓔 (.reg .tot (.arr A (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) Fx.one) c P ε₀) → 𝓔.pred .nb ε₀ →
      (∀ γ, (P.sat γ).Subsingleton) → NoChoice Q → Function.Surjective I.ofName →
      Der Sg 𝓔 (.reg .part L (.slet (.lam r) c) (P.star F) ε) →
      Der Sg 𝓔 (.reg .part L (.exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift) ((r.ren Ren.wk.lift).ren Ren.wk.lift)))) (P.star F) ε') →
      Der Sg 𝓔 (.eqReg L (.slet (.lam r) c) (.exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift) ((r.ren Ren.wk.lift).ren Ren.wk.lift)))) (P.star F))
  /-- fix-sim.  `φ`, `φ'`, `φh` are the effects of `t`, `t'` and `h` alone, for one round: the stoups of
  their typings have the effect `1` at every label (note 4.6). -/
  | fixSim {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' k'' : S.LTy} {m₁ m₂ : Mode} {K : LTyR I Γ k} {M : LTyR I Γ k'} {M' : LTyR I Γ k''} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')} {t' : RTm I Γ (.prod k k'') (.lab k'')} {h : RTm I Γ k'' (.lab k')} {φ φ' φh : Fx} :
      (φh.det ∨ (φ.det ∧ φ'.nb)) →
      Der Sg 𝓔 (.lab m₁ ((LTyR.prod K M).set Fx.one) t (M.set φ)) →
      Der Sg 𝓔 (.lab m₂ ((LTyR.prod K M').set Fx.one) t' (M'.set φ')) →
      Der Sg 𝓔 (.lab .tot (M'.set Fx.one) h (M.set φh)) →
      Der Sg 𝓔 (.lab .part L (.fix s t) M) → Der Sg 𝓔 (.lab .part L (h.ssubst (.fix s t')) M) →
      Der Sg 𝓔 (.eqLab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) →
      Der Sg 𝓔 (.eqLab L (.fix s t) (h.ssubst (.fix s t')) M)

end Ref

end SSA
