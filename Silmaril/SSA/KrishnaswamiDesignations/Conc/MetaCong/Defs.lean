module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-- A relation on terms, at every context, stoup and sort. -/
abbrev CTmRel (T : ThrModel I 𝒩) : Type :=
  (Γ : Ctx S) → (ξ : Comp Γ) → (l : S.LTy) → (P : S.CTy) → CTm T Γ ξ l P → CTm T Γ ξ l P → Prop

/-- The closure of a relation on terms under the formers of λ_lab and `observe`: one step at a
subterm. -/
inductive CTm.Cong (Rel : CTmRel T) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P → CTm T Γ ξ l P → Prop
  | base {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {u u' : CTm T Γ ξ l P} : Rel Γ ξ l P u
      u' → Cong Rel u u'
  | fst {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t t' : CTm T Γ ξ l (.lab (.prod k k'))} :
      Cong Rel t t' → Cong Rel (.fst t) (.fst t')
  | snd {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t t' : CTm T Γ ξ l (.lab (.prod k k'))} :
      Cong Rel t t' → Cong Rel (.snd t) (.snd t')
  | pairL {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {t t' : CTm T Γ ξ l (.lab k)}
      (s : CTm T Γ ξ l (.lab k')) :
      Cong Rel t t' → Cong Rel (.pair t s) (.pair t' s)
  | pairR {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} (t : CTm T Γ ξ l (.lab k))
      {s s' : CTm T Γ ξ l (.lab k')} :
      Cong Rel s s' → Cong Rel (.pair t s) (.pair t s')
  | lam {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {r r' : CTm T (A :: Γ) ξ.c l .reg} :
      Cong Rel r r' → Cong Rel (.lam r) (.lam r')
  | fixL {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {s s' : CTm T Γ ξ l (.lab k)}
      (t : CTm T Γ ξ (.prod k k') (.lab k')) : Cong Rel s s' → Cong Rel (.fix s t) (.fix s' t)
  | fixR {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} (s : CTm T Γ ξ l (.lab k))
      {t t' : CTm T Γ ξ (.prod k k') (.lab k')} : Cong Rel t t' → Cong Rel (.fix s t) (.fix s t')
  | app {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {t t' : CTm T Γ ξ l (.lab (.arr A))}
      (v : Tm S .pure ξ.ctx A) : Cong Rel t t' → Cong Rel (.app t v) (.app t' v)
  | let_ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (v : Tm S .pure ξ.ctx A)
      {r r' : CTm T (A :: Γ) ξ.c l .reg} :
      Cong Rel r r' → Cong Rel (.let_ v r) (.let_ v r')
  | op {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (f : S.EOp) (v : Tm S .pure ξ.ctx (S.esrc f))
      {r r' : CTm T (S.etrg f :: Γ) ξ.c l .reg} : Cong Rel r r' → Cong Rel (.op f v r) (.op f v r')
  | letpair {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx (.prod A B))
      {r r' : CTm T (B :: A :: Γ) ξ.c.c l .reg} : Cong Rel r r' → Cong Rel (.letpair v r)
      (.letpair v r')
  | caseL {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B))
      {r₁ r₁' : CTm T (A :: Γ) ξ.c l .reg} (r₂ : CTm T (B :: Γ) ξ.c l .reg) :
      Cong Rel r₁ r₁' → Cong Rel (.case v r₁ r₂) (.case v r₁' r₂)
  | caseR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B))
      (r₁ : CTm T (A :: Γ) ξ.c l .reg) {r₂ r₂' : CTm T (B :: Γ) ξ.c l .reg} :
      Cong Rel r₂ r₂' → Cong Rel (.case v r₁ r₂) (.case v r₁ r₂')
  | sletL {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {P : S.CTy} {t t' : CTm T Γ ξ l (.lab k)}
      (u : CTm T Γ ξ k P) :
      Cong Rel t t' → Cong Rel (.slet t u) (.slet t' u)
  | sletR {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {P : S.CTy} (t : CTm T Γ ξ l (.lab k))
      {u u' : CTm T Γ ξ k P} :
      Cong Rel u u' → Cong Rel (.slet t u) (.slet t u')
  | observe {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ))
      {r r' : CTm T (A :: Γ) ξ.g l .reg} :
      Cong Rel r r' → Cong Rel (.observe A P r) (.observe A P r')

/-- Several steps of `Rel`, each at a subterm. -/
inductive CTm.Steps (Rel : CTmRel T) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P → CTm T Γ ξ l P → Prop
  | refl {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (u : CTm T Γ ξ l P) : Steps Rel u u
  | tail {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {u u' u'' : CTm T Γ ξ l P} :
      Steps Rel u u' → CTm.Cong Rel u' u'' → Steps Rel u u''

/-- A relation on terms that is closed under substitution. -/
def CTmRel.SubstClosed (Rel : CTmRel T) : Prop :=
  ∀ (Γ Δ : Ctx S) (ξ : Comp Γ) (ζ : Comp Δ) (l : S.LTy) (P : S.CTy) (u u' : CTm T Γ ξ l P)
    (σ : MSubst ξ ζ), Rel Γ ξ l P u u' → Rel Δ ζ l P (u.subst σ) (u'.subst σ)

variable {𝓔 : CEffAlg T}

variable {Sg : Specs I} {Ax : CAx T}

/-- **The equation follows the typing**, for a relation on terms and a mode `ν`.  For a typing of
`r` at `P` in a mode that `ν` is below, and `Rel r r'`: the equation `r = r' : P`, and a typing
of `r'` at `P`, in the mode `ν`, with the same rules, at an effect with every predicate of that of
`r`.  For a label term, at the same type. -/
def CJudg.Follows (Sg : Specs I) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (b : Bool) (ν : Mode)
    (Rel : CTmRel T) :
    CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Mode.Below ν μ → ∀ r', Rel _ _ _ _ r r' → CDer Sg 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E _, CDerOn Sg 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)
  | .lab μ L t M => Mode.Below ν μ → ∀ t', Rel _ _ _ _ t t' → CDer Sg 𝓔 Ax (.eqLab b L t t' M) ∧
      CDerOn Sg 𝓔 Ax R (.lab ν L t' M)
  | _ => True

/-! ### The β rules -/

/-- **The β rules that keep a typing in the mode `ν`**: let-β, ×-β, +-β, ∧-β, ⇒-β and stoup-β in
both modes, and fix-β in the partial mode.  The unfolding of a loop typed by `fix↓` is typed in
the partial mode: it has the loop at `∃m ≺ n. M`, and the rule of the total mode gives the loop at
`∃n. M` only. -/
inductive CTm.Beta : Mode → CTmRel T
  | let_ {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (v : Tm S .pure ξ.ctx A)
      (r : CTm T (A :: Γ) ξ.c l .reg) : Beta ν Γ ξ l .reg (.let_ v r) (r.subst₁ v)
  | letpair {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx A)
      (w : Tm S .pure ξ.ctx B) (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) :
      Beta ν Γ ξ l .reg (.letpair (.pair v w) r) (r.subst₂ v w)
  | caseL {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx A)
      (r₁ : CTm T (A :: Γ) ξ.c l .reg) (r₂ : CTm T (B :: Γ) ξ.c l .reg) :
      Beta ν Γ ξ l .reg (.case (.inl v) r₁ r₂) (r₁.subst₁ v)
  | caseR {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} (v : Tm S .pure ξ.ctx B)
      (r₁ : CTm T (A :: Γ) ξ.c l .reg) (r₂ : CTm T (B :: Γ) ξ.c l .reg) :
      Beta ν Γ ξ l .reg (.case (.inr v) r₁ r₂) (r₂.subst₁ v)
  | fst {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} (t : CTm T Γ ξ l (.lab k))
      (s : CTm T Γ ξ l (.lab k')) : Beta ν Γ ξ l (.lab k) (.fst (.pair t s)) t
  | snd {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} (t : CTm T Γ ξ l (.lab k))
      (s : CTm T Γ ξ l (.lab k')) : Beta ν Γ ξ l (.lab k') (.snd (.pair t s)) s
  | app {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l .reg)
      (v : Tm S .pure ξ.ctx A) : Beta ν Γ ξ l .reg (.app (.lam r) v) (r.subst₁ v)
  /-- stoup-β, for a region and for a label term -/
  | slet {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {P : S.CTy} (t : CTm T Γ ξ l (.lab k))
      (u : CTm T Γ ξ k P) : Beta ν Γ ξ l P (.slet t u) (u.ssubst t)
  /-- fix-β, in the partial mode -/
  | fix {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} (s : CTm T Γ ξ l (.lab k))
      (t : CTm T Γ ξ (.prod k k') (.lab k')) :
      Beta .part Γ ξ l (.lab k') (.fix s t) (t.ssubst (.pair s (.fix s t)))

end Ref

end SSA.Designated
