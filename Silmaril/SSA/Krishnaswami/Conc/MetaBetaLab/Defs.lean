module

public import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) The β rules of label terms, and ⇒-β (notes/concurrent/theorems.md 6.1)

The typing of the right side of a β rule from that of the left side, for the rules whose left
side has a label term that is inverted: a derivation without `ro-inv` and `eq-effect`, with a set of
rules that has those of the block of (S6).

* `CDerOn.fst_inv`, `CDerOn.snd_inv`, `CDerOn.pair_inv`: **the rules of `∧` can be inverted.**  The types
  of the two components of a pair are met under `meet` and are quantified under `∃`, since `⊓` and
  `∃` of label types are taken componentwise.
* `CDerOn.and_beta1`, `CDerOn.and_beta2`: **∧-β**.  `CDerOn.andBeta1_left`, `CDerOn.andBeta2_left`: the rules
  of equality with the typing of the left side only.
* `CEffAlg.WkBound`: every effect over `Γ, x` is below a weakened effect with the same predicates.
* `CDerOn.arr_beta`: **⇒-β**, for an effect algebra with `WkBound`: `r[v/x]` has the type of
  `(λx. r) v`, at an effect with every predicate of the effect of `(λx. r) v`.  `CDerOn.arrBeta_left`.
* `CDerOn.slet_beta_lab`: **stoup-β for a label term** (for a region: `CDerOn.slet_beta`,
  `Conc/MetaInv.lean`).  `CDerOn.fix_beta`: **fix-β in the partial mode**.  Both by (S4), so the
  conclusion is in `CDer` and the laws are closed under substitution.  `CDerOn.stoupBetaLab_left`,
  `CDerOn.stoupBetaReg_left`, `CDerOn.fixBeta_left`.

**⇒-β and `WkBound`.**  The effect of `(λx. r) v` is any effect whose predicates are among those
of the type of `λx. r`, and that type has the predicates only.  The body `r` has its own effect,
and where the derivation has an `∃y` above the abstraction, that effect is over `Γ, y, x`.  After
the substitution it is over `Γ, y`, and the rule `∃` asks for a weakened effect: with `r` the region
`let z = read(x); let w = g(z); k(w)` at the type `∃y. x ↦ y`, the effect of `r` under `∃y` is
`⟨read(x)⟩ · ⟨g(y)⟩`, by (F4) from `z = y`.  `sub-effect` takes `y` out with `⟨g(y)⟩ ≤ ⟨g(−)⟩`, and
`WkBound` says that this can be done in every effect and loses no predicate.  The laws of `CEffAlg`
do not say it: they give `⟨f(−)⟩` no predicate, and an effect need not be built from the
generators.

The motives of the inductions on the block are functions of the label term defined by cases
(`FstInv`, `PairInv`, `LamBeta`, …): the type of a label term is an index of `CTm`, so "the term is
a pair" is not an equation between terms of one type.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-! ### The rules of `∧`, inverted -/

/-- What the inversion of `fst` says of a label term and a type. -/
def FstInv (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fst u, M => ∃ M₂, CDerOn Sg 𝓔 Ax R (.lab μ L u (.prod M M₂))
  | _, _, _ => True

/-- What the inversion of `snd` says of a label term and a type. -/
def SndInv (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .snd u, M => ∃ M₁, CDerOn Sg 𝓔 Ax R (.lab μ L u (.prod M₁ M))
  | _, _, _ => True

/-- What the inversion of the pair says of a label term and a type. -/
def PairInv (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .pair t s, .prod M₁ M₂ =>
      CDerOn Sg 𝓔 Ax R (.lab μ L t M₁) ∧ CDerOn Sg 𝓔 Ax R (.lab μ L s M₂)
  | _, _, _ => True

/-! ### ⇒-β -/

/-- **Every effect over `Γ, x` is below a weakened effect with the same predicates.**  It holds
where an effect is its three predicates, as at the standard model.  Where the effects are built
from the generators, it holds if `⟨f(−)⟩` has the predicates of `⟨f(v)⟩`, and likewise for the
other generators with an argument: the variable is taken out of each generator. -/
def CEffAlg.WkBound (𝓔 : CEffAlg T) : Prop :=
  ∀ {Γ : Ctx S} {A : S.Ty} (P : CAssn T (A :: Γ)) (ε : 𝓔.E (A :: Γ)),
    ∃ ε' : 𝓔.E Γ, 𝓔.le P ε (𝓔.wk ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)

/-- What ⇒-β says of a label term and a type: if the term is `λx. r` and the type is
`(x : A) ⇒ P ! φ`, then `r[v/x]` has every type that entails `P[v/x]`, at an effect with the
predicates of `φ`. -/
def LamBeta (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ (v : Tm S .pure Γ A) (Q : CAssn T Γ),
      Q.Entails (P.subst v) →
      ∃ ε : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) Q ε) ∧ (𝓔.fx ε).le φ
  | _, _, _ => True

/-! ### stoup-β for a label term, and fix-β -/

/-- What stoup-β says of a label term and a type. -/
def SletBeta (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .slet t s, K => CDer Sg 𝓔 Ax (.lab μ L (s.ssubst t) K)
  | _, _, _ => True

/-- What fix-β says of a label term and a type: the unfolding has the type, in the partial
mode. -/
def FixBeta (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fix s t, M => CDer Sg 𝓔 Ax (.lab .part L (t.ssubst (.pair s (.fix s t))) M)
  | _, _, _ => True

end Ref

end SSA
