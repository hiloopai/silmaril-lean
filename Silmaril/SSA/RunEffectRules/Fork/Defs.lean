module

public import Silmaril.SSA.RunEffects.ExitTags.Defs

/-! The stop post of a spawned thread in Neel Krishnaswami's §7.3 rule. -/

@[expose] public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- Change the child's unit return into a stop depositing the declared
post. Empty-stop sequencing alone does not implement this conversion. -/
def StopsNb (T : ThrModel I.toInterpretation 𝒩) : Prop :=
  ∀ {X : Type} [Nominal A X] (Q : T.Fml) (D : Finset A) (p : Part A W T.Fml)
    (c : T.Tr (I.lab (.arr .unit))), supp p ⊆ D →
    Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 ∈ T.sem Q}) (fun _ => ∅) D c p →
    Reserved.NbR I.Mt T.sem (fun _ => ∅) D c p →
    Reserved.NbR I.Mt T.sem (fun _ => T.sem Q) D (c.bind fun _ => (Tree.stopT : T.Tr X)) p

end SSA.RunEffects.Judgment
