module

public import Silmaril.SSA.RunEffects.ExitTags.Defs

/-! The tree premise of Neel Krishnaswami's §7.3 rule for feedback.
The invariant concerns reentry. The stoup checks exit tags separately. -/

@[expose] public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- One loop body and predicate. Every admitted round is valid on runs
with the invariant on the right summand. -/
def Iterates (T : ThrModel I.toInterpretation 𝒩) (π : Pred)
    {X Y : Type} [Nominal A X] [Nominal A Y] (c : X → T.Tr (Y ⊕ X)) : Prop :=
  ∀ (s : Finset A) (J : Set (X × Part A W T.Fml)), FunSupports (↑s : Set A) c →
    (∀ D x p, s ⊆ D → supp x ⊆ D → supp p ⊆ D → (x, p) ∈ J →
      Pool.ValidRuns I.Mt T.sem (fun _ => sumPost Set.univ J) (fun _ => ∅) D (c x) p ∧
        Reserved.UnitR I.Mt T.sem D (c x) p π) →
    ∀ D x p, s ⊆ D → supp x ⊆ D → supp p ⊆ D → (x, p) ∈ J →
      Reserved.UnitR I.Mt T.sem D (Tree.dagger c x) p π

def IterLaw (T : ThrModel I.toInterpretation 𝒩) (π : Pred) : Prop :=
  ∀ {X Y : Type} [Nominal A X] [Nominal A Y] (c : X → T.Tr (Y ⊕ X)), Iterates T π c

end SSA.RunEffects.Judgment
