module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRules.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Judg.Thms

@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Ref.ModelD16 𝔸 S W} {T : ThrModelD16 I}
  {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop}

/-- A sufficient test for the read-only invariant rule. At a derivable
read-only region, safety must admit the stronger exit test that the
entire logical holding equals the input. It is enough to check this
on known inputs in the precondition. -/
def ReadBack (J : Safety.Moded T Sg) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T)
    (R : Bool → CRuleD16 → Prop) : Prop :=
  ∀ {μ : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ},
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε) → 𝓔.pred .ro ε →
    ∀ γ ρ D, (J.rel μ).er ρ ∈ P.sat γ → supp (𝔸 := 𝔸) γ ⊆ D → (J.rel μ).Kn D ρ →
      (J.rel μ).safe (L.at γ) D (r.den γ) ρ →
      (J.rel μ).safe (fun x => L.at γ x ∩ {(J.rel μ).er ρ}) D (r.den γ) ρ

end Silmaril.SSA.MixedDerivations
