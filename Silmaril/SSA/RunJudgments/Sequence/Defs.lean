module

public import Silmaril.SSA.RunEffects.ExitTags.Defs

/-!
# Sequencing premise for an individual run effect

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§7.3, 7.9–7.10 at `4b7f6b5085ac930ff26a10957c82338f8e0799eb`.
This is Silmaril's formulation for a particular pair of trees.
-/

@[expose] public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- The tree half of sequencing. The intermediate post is on runs.
Only continuations at admitted exits with known value and part are tested.
The tree bound for determinacy can depend on the exit part. -/
def Binds (T : ThrModel I.toInterpretation 𝒩) (π : Pred)
    {X Y : Type} [Nominal A X] [Nominal A Y]
    (c : T.Tr X) (d : X → T.Tr Y) : Prop :=
  ∀ (D : Finset A) (p : Part A W T.Fml) (Mid : Set (X × Part A W T.Fml)),
    supp p ⊆ D → FunSupports (↑D : Set A) d →
    Pool.ValidRuns I.Mt T.sem (fun _ => Mid) (fun _ => ∅) D c p →
    Reserved.UnitR I.Mt T.sem D c p π →
    (∀ K x r, D ⊆ K → supp x ⊆ K → supp r ⊆ K → (x, r) ∈ Mid →
      Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) K (d x) r ∧
        Reserved.UnitR I.Mt T.sem K (d x) r π) →
    Reserved.UnitR I.Mt T.sem D (Tree.bind c d) p π

/-- A model-level sequencing law can supply the local premise. -/
def BindLaw (T : ThrModel I.toInterpretation 𝒩) (π : Pred) : Prop :=
  ∀ {X Y : Type} [Nominal A X] [Nominal A Y] (c : T.Tr X) (d : X → T.Tr Y), Binds T π c d

end SSA.RunEffects.Judgment
