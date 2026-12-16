module

public import Silmaril.SSA.Krishnaswami.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-! ### The rules of `∧`, inverted -/

/-- What the inversion of `fst` says of a label term and a type. -/
def FstInvRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (R : CRuleRev → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fst u, M => ∃ M₂, CDerOnRev Sg 𝓔 Ax R (.lab μ L u (.prod M M₂))
  | _, _, _ => True

/-- What the inversion of `snd` says of a label term and a type. -/
def SndInvRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (R : CRuleRev → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .snd u, M => ∃ M₁, CDerOnRev Sg 𝓔 Ax R (.lab μ L u (.prod M₁ M))
  | _, _, _ => True

/-- What the inversion of the pair says of a label term and a type. -/
def PairInvRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (R : CRuleRev → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .pair t s, .prod M₁ M₂ =>
      CDerOnRev Sg 𝓔 Ax R (.lab μ L t M₁) ∧ CDerOnRev Sg 𝓔 Ax R (.lab μ L s M₂)
  | _, _, _ => True

/-! ### ⇒-β -/

/-- **Every effect over `Γ, x` is below a weakened effect with the same predicates.**  It holds
where an effect is its three predicates, as at the standard model.  Where the effects are built
from the generators, it holds if `⟨f(−)⟩` has the predicates of `⟨f(v)⟩`, and likewise for the
other generators with an argument: the variable is taken out of each generator. -/
def CEffAlgRev.WkBound (𝓔 : CEffAlgRev T) : Prop :=
  ∀ {Γ : Ctx S} {A : S.Ty} (P : CAssn T (A :: Γ)) (ε : 𝓔.E (A :: Γ)),
    ∃ ε' : 𝓔.E Γ, 𝓔.le P ε (𝓔.wk ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)

/-- What ⇒-β says of a label term and a type: if the term is `λx. r` and the type is
`(x : A) ⇒ P ! φ`, then `r[v/x]` has every type that entails `P[v/x]`, at an effect with the
predicates of `φ`. -/
def LamBetaRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (R : CRuleRev → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ (v : Tm S .pure Γ A) (Q : CAssn T Γ),
      Q.Entails (P.subst v) →
      ∃ ε : 𝓔.E Γ, CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) Q ε) ∧ (𝓔.fx ε).le φ
  | _, _, _ => True

/-! ### stoup-β for a label term, and fix-β -/

/-- What stoup-β says of a label term and a type. -/
def SletBetaRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .slet t s, K => CDerRev Sg 𝓔 Ax (.lab μ L (s.ssubst t) K)
  | _, _, _ => True

/-- What fix-β says of a label term and a type: the unfolding has the type, in the partial
mode. -/
def FixBetaRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fix s t, M => CDerRev Sg 𝓔 Ax (.lab .part L (t.ssubst (.pair s (.fix s t))) M)
  | _, _, _ => True

end Ref

end SSA
