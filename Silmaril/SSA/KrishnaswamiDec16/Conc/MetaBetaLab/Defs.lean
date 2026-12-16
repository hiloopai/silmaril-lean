module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-! ### The rules of `∧`, inverted -/

/-- What the inversion of `fst` says of a label term and a type. -/
def FstInvD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .fst u, M => ∃ M₂, CDerOnD16 Sg 𝓔 Ax R (.lab μ L u (.prod M M₂))
  | _, _, _ => True

/-- What the inversion of `snd` says of a label term and a type. -/
def SndInvD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .snd u, M => ∃ M₁, CDerOnD16 Sg 𝓔 Ax R (.lab μ L u (.prod M₁ M))
  | _, _, _ => True

/-- What the inversion of the pair says of a label term and a type. -/
def PairInvD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .pair t s, .prod M₁ M₂ =>
      CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M₁) ∧ CDerOnD16 Sg 𝓔 Ax R (.lab μ L s M₂)
  | _, _, _ => True

/-! ### ⇒-β -/

/-- What ⇒-β says of a label term and a type: if the term is `λx. r` and the type is
`(x : A) ⇒ P ! φ`, then `r[v/x]` has every type that entails `P[v/x]`, at an effect with the
predicates of `φ`. -/
def LamBetaD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ (v : Tm S .pure Γ A) (Q : CAssnD16 T Γ),
      Q.Entails (P.subst v) →
      ∃ ε : 𝓔.E Γ, CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) Q ε) ∧ (𝓔.fx ε).le φ
  | _, _, _ => True

/-! ### stoup-β for a label term, and fix-β -/

/-- What stoup-β says of a label term and a type, with the rules `R`. -/
def SletBetaD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .slet t s, K => CDerOnD16 Sg 𝓔 Ax R (.lab μ L (s.ssubst t) K)
  | _, _, _ => True

/-- What fix-β says of a label term and a type, with the rules `R`: the unfolding has the type, in
the partial mode. -/
def FixBetaD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop)
    {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .fix s t, M => CDerOnD16 Sg 𝓔 Ax R (.lab .part L (t.ssubst (.pair s (.fix s t))) M)
  | _, _, _ => True

end Ref

end SSA
