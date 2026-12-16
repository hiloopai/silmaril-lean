module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaBeta.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-! ### The rules of `∧`, inverted -/

/-- What the inversion of `fst` says of a label term and a type. -/
def FstInv9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTm9BA T Γ ξ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .fst u, M => ∃ M₂, CDerOn9BA Sg 𝓔 Ax R (.lab μ L u (.prod M M₂))
  | _, _, _ => True

/-- What the inversion of `snd` says of a label term and a type. -/
def SndInv9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTm9BA T Γ ξ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .snd u, M => ∃ M₁, CDerOn9BA Sg 𝓔 Ax R (.lab μ L u (.prod M₁ M))
  | _, _, _ => True

/-- What the inversion of the pair says of a label term and a type. -/
def PairInv9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTm9BA T Γ ξ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .pair t s, .prod M₁ M₂ =>
      CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M₁) ∧ CDerOn9BA Sg 𝓔 Ax R (.lab μ L s M₂)
  | _, _, _ => True

/-! ### ⇒-β -/

/-- What ⇒-β says of a label term and a type: if the term is `λx. r` and the type is
`(x : A) ⇒ P ! φ`, then `r[v/x]` has every type that entails `P[v/x]`, at an effect with the
predicates of `φ`. -/
def LamBeta9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTm9BA T Γ ξ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ (v : Tm S .pure ξ.ctx A) (Q : CAssnD16 T Γ),
      Q.Entails (P.subst v.lg) →
      ∃ ε : 𝓔.E Γ, CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) Q ε) ∧ (𝓔.fx ε).le φ
  | _, _, _ => True

/-! ### stoup-β for a label term, and fix-β -/

/-- What stoup-β says of a label term and a type, with the rules `R`. -/
def SletBeta9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTm9BA T Γ ξ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .slet t s, K => CDerOn9BA Sg 𝓔 Ax R (.lab μ L (s.ssubst t) K)
  | _, _, _ => True

/-- What fix-β says of a label term and a type, with the rules `R`: the unfolding has the type, in
the partial mode. -/
def FixBeta9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTm9BA T Γ ξ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .fix s t, M => CDerOn9BA Sg 𝓔 Ax R (.lab .part L (t.ssubst (.pair s (.fix s t))) M)
  | _, _, _ => True

end Ref

end SSA
