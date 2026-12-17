module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaBetaLab.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}

/-- What the inversion of `fst` says of a label term and a type. -/
def FstInv (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fst u, M => ∃ M₂, CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M M₂))
  | _, _, _ => True

/-- What the inversion of `snd` says of a label term and a type. -/
def SndInv (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .snd u, M => ∃ M₁, CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M₁ M))
  | _, _, _ => True

/-- What the inversion of the pair says of a label term and a type. -/
def PairInv (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .pair t s, .prod M₁ M₂ =>
      CDerOn 𝒪 𝓔 Ax R (.lab μ L t M₁) ∧ CDerOn 𝒪 𝓔 Ax R (.lab μ L s M₂)
  | _, _, _ => True

/-- What ⇒-β says of a label term and a type: if the term is `λx. r` and the type is
`(x : A) ⇒ P ! φ`, then `r[v/x]` has every type that entails `P[v/x]`, at an effect with the
predicates of `φ`. -/
def LamBeta (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ (v : Tm S .pure ξ.ctx A) (Q : CAssn T Γ),
      Q.Entails (P.subst v.lg) →
      ∃ ε : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) Q ε) ∧ (𝓔.fx ε).le φ
  | _, _, _ => True

/-- What stoup-β says of a label term and a type, with the rules `R`. -/
def SletBeta (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .slet t s, K => CDerOn 𝒪 𝓔 Ax R (.lab μ L (s.ssubst t) K)
  | _, _, _ => True

/-- What fix-β says of a label term and a type, with the rules `R`: the unfolding has the type, in
the partial mode. -/
def FixBeta (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fix s t, M => CDerOn 𝒪 𝓔 Ax R (.lab .part L (t.ssubst (.pair s (.fix s t))) M)
  | _, _, _ => True

end SSA.V2cf150ea.Ref
