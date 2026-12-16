module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Embed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaCong.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# (S8) Several steps: an equation follows a typing through a context
(notes/concurrent/theorems.md 6.1, (S7), (S8))

(S8) for one step asks the typing of the two sides of an instance of an axiom.  For several
steps the terms between must be typed, and a derivation in λ_lab does not type them.  Here they
are typed from the first term, for the steps that keep the typing.

* `CTm.Cong Rel`: the closure of a relation on terms under the formers of λ_lab: one step of
  `Rel` at a subterm, under any of `π₁`, `π₂`, `⟨−, −⟩`, `λ`, `fix`, a jump, `let`, an operation,
  `let (x, y)`, `case` and `let k' = −; −`.  `CTm.Steps Rel`: several such steps.
* `CJudg.Follows Rel`, at a mode `ν`: what it is for the equation to follow a typing: if `r` is
  typed at `P` with the effect `ε`, in a mode that `ν` is below, and `Rel r r'`, then `r = r' : P`
  is derivable, and `r'` is typed at `P`, in the mode `ν`, with the same rules, at an effect `ε'`
  with every predicate of `ε`.  For a label term, at the same type.
* `CDerOn.follows`: **if the equation follows every typing for `Rel`, it does for
  `CTm.Cong Rel`**, where `Rel` is closed under substitution, for derivations with the rules of
  the block of (S6) and without `ro-inv` and `eq-effect`.  By induction on the typing derivation
  of the term: a structural rule has its rule of equality, and the rule of a former has its
  congruence.  The other subterms get `refl` from their typings.
* `CDerOn.follows_steps_reg`, `CDerOn.follows_steps_lab`: the same for several steps: the terms
  between are typed, each from the one before, and the equations are joined by `trans`.
* `CTm.Beta ν`: **the β rules that keep a typing in the mode `ν`**: let-β, ×-β, +-β, ∧-β, ⇒-β and
  stoup-β in both modes, and fix-β in the partial mode.  `CTm.Beta.follows`: the equation follows
  every typing for them, by (S7).
* `CDerOn.beta_steps_reg`, `CDerOn.beta_steps_lab`: **(S8) for several β steps, each at any
  subterm, from the typing of the first term alone.**
* `LBeta ν`: one step of these β rules at a subterm of a term of λ_lab.  It is an equation of
  λ_lab (`LBeta.leqv`), and its embedding is a step of `CTm.Cong (CTm.Beta ν)` (`LBeta.emb`).
  `LBeta.cder_reg`, `LBeta.cder_lab`: **(S8) for the terms of λ_lab**: if `r` reduces to `r'` by
  several such steps and `r`, embedded, is typed at `P`, then `r = r'` in λ_lab, the equation of
  the embedded terms is derivable at `P`, and `r'`, embedded, is typed at `P`.
* `CDerOn.beta_join_reg`, `LBeta.cder_join_reg` and the two for label terms: **two terms typed at
  `P` with a common reduct are equal at `P`**: (S8) as it is stated, with both sides typed, for a
  derivation of λ_lab that reduces both sides to one term.

**The effect.**  A step of ⇒-β does not keep the effect: the effect of `(λx. r) v` is any effect
whose predicates are among those of the label, and `r[v/x]` has the effect of `r`.  So the term
after a step is typed at an effect with the predicates of the one before, and the rules that
ask one effect of two premises are met by a join (`∨`, and `case`, which has a join in its
conclusion), and the rules that ask a weakened effect by (F10).  No `eq-effect` is used, so
the typing after a step is again one that (S6) inverts.

**The mode.**  fix-β does not keep a typing in the total mode: a loop typed by `fix↓` at `∃n. M`
has its unfolding typed with the loop at `∃m ≺ n. M`, which the rule of the total mode does not
give, and the loop has in the partial mode.  So the typing after the steps is in a mode `ν` below
that of the first term, and the β rules are those of `ν`: at the mode of the first term, the mode
is kept and there is no fix-β; at the partial mode there is fix-β, and a typing of the total mode
is first taken to the partial mode.  In the induction every premise is taken to `ν`: a rule that
has both modes is used at `ν`, `forget-↓` goes away, and `fix↓` above a step of the partial mode
becomes `fix`.

**stoup-β and fix-β** are by (S4) with its conclusion in the rules of the typing
(`StoupRules.of_noEqEffect`, `Conc/MetaStoup.lean`), so the typing after such a step is again one
without `ro-inv` and `eq-effect`.  That asks the rules of the partial mode where the set has those
of the total mode (`CRule.HasPart`), and, for fix-β, the rule of a pair.

**Not here.**  `ro-inv`: no rule of equality follows a typing through it.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- A relation on terms, at every context, stoup and sort. -/
abbrev CTmRel (T : ThrModelD16 I) : Type :=
  (Γ : Ctx S) → (l : S.LTy) → (P : S.CTy) → CTmD16 T Γ l P → CTmD16 T Γ l P → Prop

/-- The closure of a relation on terms under the formers of λ_lab: one step at a subterm. -/
inductive CTmD16.Cong (Rel : CTmRel T) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → CTmD16 T Γ l P → Prop
  | base {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {u u' : CTmD16 T Γ l P} : Rel Γ l P u u' → Cong Rel u u'
  | fst {Γ : Ctx S} {l k k' : S.LTy} {t t' : CTmD16 T Γ l (.lab (.prod k k'))} :
      Cong Rel t t' → Cong Rel (.fst t) (.fst t')
  | snd {Γ : Ctx S} {l k k' : S.LTy} {t t' : CTmD16 T Γ l (.lab (.prod k k'))} :
      Cong Rel t t' → Cong Rel (.snd t) (.snd t')
  | pairL {Γ : Ctx S} {l k k' : S.LTy} {t t' : CTmD16 T Γ l (.lab k)} (s : CTmD16 T Γ l (.lab k')) :
      Cong Rel t t' → Cong Rel (.pair t s) (.pair t' s)
  | pairR {Γ : Ctx S} {l k k' : S.LTy} (t : CTmD16 T Γ l (.lab k)) {s s' : CTmD16 T Γ l (.lab k')} :
      Cong Rel s s' → Cong Rel (.pair t s) (.pair t s')
  | lam {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {r r' : CTmD16 T (A :: Γ) l .reg} :
      Cong Rel r r' → Cong Rel (.lam r) (.lam r')
  | fixL {Γ : Ctx S} {l k k' : S.LTy} {s s' : CTmD16 T Γ l (.lab k)}
      (t : CTmD16 T Γ (.prod k k') (.lab k')) : Cong Rel s s' → Cong Rel (.fix s t) (.fix s' t)
  | fixR {Γ : Ctx S} {l k k' : S.LTy} (s : CTmD16 T Γ l (.lab k))
      {t t' : CTmD16 T Γ (.prod k k') (.lab k')} : Cong Rel t t' → Cong Rel (.fix s t) (.fix s t')
  | app {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {t t' : CTmD16 T Γ l (.lab (.arr A))}
      (v : Tm S .pure Γ A) : Cong Rel t t' → Cong Rel (.app t v) (.app t' v)
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) {r r' : CTmD16 T (A :: Γ) l .reg} :
      Cong Rel r r' → Cong Rel (.let_ v r) (.let_ v r')
  | op {Γ : Ctx S} {l : S.LTy} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
      {r r' : CTmD16 T (S.etrg f :: Γ) l .reg} : Cong Rel r r' → Cong Rel (.op f v r) (.op f v r')
  | letpair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      {r r' : CTmD16 T (B :: A :: Γ) l .reg} : Cong Rel r r' → Cong Rel (.letpair v r) (.letpair v r')
  | caseL {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      {r₁ r₁' : CTmD16 T (A :: Γ) l .reg} (r₂ : CTmD16 T (B :: Γ) l .reg) :
      Cong Rel r₁ r₁' → Cong Rel (.case v r₁ r₂) (.case v r₁' r₂)
  | caseR {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      (r₁ : CTmD16 T (A :: Γ) l .reg) {r₂ r₂' : CTmD16 T (B :: Γ) l .reg} :
      Cong Rel r₂ r₂' → Cong Rel (.case v r₁ r₂) (.case v r₁ r₂')
  | sletL {Γ : Ctx S} {l k : S.LTy} {P : S.CTy} {t t' : CTmD16 T Γ l (.lab k)} (u : CTmD16 T Γ k P) :
      Cong Rel t t' → Cong Rel (.slet t u) (.slet t' u)
  | sletR {Γ : Ctx S} {l k : S.LTy} {P : S.CTy} (t : CTmD16 T Γ l (.lab k)) {u u' : CTmD16 T Γ k P} :
      Cong Rel u u' → Cong Rel (.slet t u) (.slet t u')

/-- Several steps of `Rel`, each at a subterm. -/
inductive CTmD16.Steps (Rel : CTmRel T) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → CTmD16 T Γ l P → Prop
  | refl {Γ : Ctx S} {l : S.LTy} {P : S.CTy} (u : CTmD16 T Γ l P) : Steps Rel u u
  | tail {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {u u' u'' : CTmD16 T Γ l P} :
      Steps Rel u u' → CTmD16.Cong Rel u' u'' → Steps Rel u u''

/-- A relation on terms that is closed under substitution. -/
def CTmRel.SubstClosed (Rel : CTmRel T) : Prop :=
  ∀ (Γ Δ : Ctx S) (l : S.LTy) (P : S.CTy) (u u' : CTmD16 T Γ l P) (σ : Subst Γ Δ),
    Rel Γ l P u u' → Rel Δ l P (u.subst σ) (u'.subst σ)

variable {𝓔 : CEffAlgD16 T}

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- **The equation follows the typing**, for a relation on terms and a mode `ν`.  For a typing of
`r` at `P` in a mode that `ν` is below, and `Rel r r'`: the equation `r = r' : P`, and a typing
of `r'` at `P`, in the mode `ν`, with the same rules, at an effect with every predicate of that of
`r`.  For a label term, at the same type. -/
def CJudgD16.Follows (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (b : Bool) (ν : Mode)
    (Rel : CTmRel T) :
    CJudgD16 T 𝓔 → Prop
  | .reg μ L r P ε => Mode.Below ν μ → ∀ r', Rel _ _ _ r r' → CDerD16 Sg 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E _, CDerOnD16 Sg 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)
  | .lab μ L t M => Mode.Below ν μ → ∀ t', Rel _ _ _ t t' → CDerD16 Sg 𝓔 Ax (.eqLab b L t t' M) ∧
      CDerOnD16 Sg 𝓔 Ax R (.lab ν L t' M)
  | _ => True

/-! ### The β rules -/

/-- **The β rules that keep a typing in the mode `ν`**: let-β, ×-β, +-β, ∧-β, ⇒-β and stoup-β in
both modes, and fix-β in the partial mode.  The unfolding of a loop typed by `fix↓` is typed in
the partial mode: it has the loop at `∃m ≺ n. M`, and the rule of the total mode gives the loop at
`∃n. M` only. -/
inductive CTmD16.Beta : Mode → CTmRel T
  | let_ {ν : Mode} {Γ : Ctx S} {l : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A)
      (r : CTmD16 T (A :: Γ) l .reg) : Beta ν Γ l .reg (.let_ v r) (r.subst₁ v)
  | letpair {ν : Mode} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (w : Tm S .pure Γ B) (r : CTmD16 T (B :: A :: Γ) l .reg) :
      Beta ν Γ l .reg (.letpair (.pair v w) r) (r.subst₂ v w)
  | caseL {ν : Mode} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (r₁ : CTmD16 T (A :: Γ) l .reg) (r₂ : CTmD16 T (B :: Γ) l .reg) :
      Beta ν Γ l .reg (.case (.inl v) r₁ r₂) (r₁.subst₁ v)
  | caseR {ν : Mode} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ B)
      (r₁ : CTmD16 T (A :: Γ) l .reg) (r₂ : CTmD16 T (B :: Γ) l .reg) :
      Beta ν Γ l .reg (.case (.inr v) r₁ r₂) (r₂.subst₁ v)
  | fst {ν : Mode} {Γ : Ctx S} {l k k' : S.LTy} (t : CTmD16 T Γ l (.lab k))
      (s : CTmD16 T Γ l (.lab k')) : Beta ν Γ l (.lab k) (.fst (.pair t s)) t
  | snd {ν : Mode} {Γ : Ctx S} {l k k' : S.LTy} (t : CTmD16 T Γ l (.lab k))
      (s : CTmD16 T Γ l (.lab k')) : Beta ν Γ l (.lab k') (.snd (.pair t s)) s
  | app {ν : Mode} {Γ : Ctx S} {l : S.LTy} {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg)
      (v : Tm S .pure Γ A) : Beta ν Γ l .reg (.app (.lam r) v) (r.subst₁ v)
  /-- stoup-β, for a region and for a label term -/
  | slet {ν : Mode} {Γ : Ctx S} {l k : S.LTy} {P : S.CTy} (t : CTmD16 T Γ l (.lab k))
      (u : CTmD16 T Γ k P) : Beta ν Γ l P (.slet t u) (u.ssubst t)
  /-- fix-β, in the partial mode -/
  | fix {Γ : Ctx S} {l k k' : S.LTy} (s : CTmD16 T Γ l (.lab k))
      (t : CTmD16 T Γ (.prod k k') (.lab k')) :
      Beta .part Γ l (.lab k') (.fix s t) (t.ssubst (.pair s (.fix s t)))

end Ref

/-! ### The terms of λ_lab -/

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open LTm in
/-- One β step of the mode `ν` at a subterm of a term of λ_lab: let-β, ×-β, +-β, ∧-β, ⇒-β or
stoup-β, or, in the partial mode, fix-β.  λ_lab has no modes: the mode is that of the typing of
the embedded term that the step keeps (`CTm.Beta`). -/
inductive LBeta : Mode → {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → LTm S Γ L P → Prop
  | let_beta {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A)
      (r : Reg S (A :: Γ) L) : LBeta ν (let_ v r) (r.subst₁ v)
  | letpair_beta {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (w : Tm S .pure Γ B) (r : Reg S (B :: A :: Γ) L) :
      LBeta ν (letpair (.pair v w) r) (r.subst₂ v w)
  | case_beta_l {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) : LBeta ν (case (.inl v) r₁ r₂) (r₁.subst₁ v)
  | case_beta_r {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ B)
      (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) : LBeta ν (case (.inr v) r₁ r₂) (r₂.subst₁ v)
  | fst_pair {ν : Mode} {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) :
      LBeta ν (fst (pair t s)) t
  | snd_pair {ν : Mode} {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) :
      LBeta ν (snd (pair t s)) s
  | arr_beta {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (r : Reg S (A :: Γ) L)
      (v : Tm S .pure Γ A) : LBeta ν (app (lam r) v) (r.subst₁ v)
  | fst {ν : Mode} {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : Lbl S Γ L (.prod M₁ M₂)} :
      LBeta ν t t' → LBeta ν (fst t) (fst t')
  | snd {ν : Mode} {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : Lbl S Γ L (.prod M₁ M₂)} :
      LBeta ν t t' → LBeta ν (snd t) (snd t')
  | pairL {ν : Mode} {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : Lbl S Γ L M₁} (s : Lbl S Γ L M₂) :
      LBeta ν t t' → LBeta ν (pair t s) (pair t' s)
  | pairR {ν : Mode} {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) {s s' : Lbl S Γ L M₂} :
      LBeta ν s s' → LBeta ν (pair t s) (pair t s')
  | lam {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {r r' : Reg S (A :: Γ) L} :
      LBeta ν r r' → LBeta ν (lam r) (lam r')
  | fixL {ν : Mode} {Γ : Ctx S} {L L' M : S.LTy} {s s' : Lbl S Γ L L'}
      (t : Lbl S Γ (.prod L' M) M) : LBeta ν s s' → LBeta ν (fix s t) (fix s' t)
  | fixR {ν : Mode} {Γ : Ctx S} {L L' M : S.LTy} (s : Lbl S Γ L L')
      {t t' : Lbl S Γ (.prod L' M) M} : LBeta ν t t' → LBeta ν (fix s t) (fix s t')
  | app {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {t t' : Lbl S Γ L (.arr A)}
      (v : Tm S .pure Γ A) : LBeta ν t t' → LBeta ν (app t v) (app t' v)
  | let_ {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A)
      {r r' : Reg S (A :: Γ) L} : LBeta ν r r' → LBeta ν (let_ v r) (let_ v r')
  | op {ν : Mode} {Γ : Ctx S} {L : S.LTy} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
      {r r' : Reg S (S.etrg f :: Γ) L} : LBeta ν r r' → LBeta ν (op f v r) (op f v r')
  | letpair {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      {r r' : Reg S (B :: A :: Γ) L} : LBeta ν r r' → LBeta ν (letpair v r) (letpair v r')
  | caseL {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      {r₁ r₁' : Reg S (A :: Γ) L} (r₂ : Reg S (B :: Γ) L) :
      LBeta ν r₁ r₁' → LBeta ν (case v r₁ r₂) (case v r₁' r₂)
  | caseR {ν : Mode} {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      (r₁ : Reg S (A :: Γ) L) {r₂ r₂' : Reg S (B :: Γ) L} :
      LBeta ν r₂ r₂' → LBeta ν (case v r₁ r₂) (case v r₁ r₂')
  | sletL {ν : Mode} {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {t t' : Lbl S Γ L M} (u : LTm S Γ M P) :
      LBeta ν t t' → LBeta ν (slet t u) (slet t' u)
  | sletR {ν : Mode} {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (t : Lbl S Γ L M) {u u' : LTm S Γ M P} :
      LBeta ν u u' → LBeta ν (slet t u) (slet t u')
  | slet_beta {ν : Mode} {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (t : Lbl S Γ L M)
      (u : LTm S Γ M P) : LBeta ν (slet t u) (u.ssubst t)
  | fix_beta {Γ : Ctx S} {L L' M : S.LTy} (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M) :
      LBeta .part (fix s t) (t.ssubst (pair s (fix s t)))

end SSA
