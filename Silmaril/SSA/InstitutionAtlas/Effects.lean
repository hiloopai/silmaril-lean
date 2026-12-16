module

public import Silmaril.SSA.CalculusInstitution.Examples
public import Silmaril.SSA.CalculusInstitution.SetFragments
public import Silmaril.SSA.LabelSyntax.Thms

/-!
# Two routes to an enriched equation

Use Neel Krishnaswami's Set Kleisli model with a common interpretation of
the direct and label effects. The two embeddings generally have different
judgments, even when their equations have the same truth value.
-/

@[expose] public section

noncomputable section

namespace Silmaril.SSA.InstitutionAtlas.Effects

open _root_.SSA CalculusInstitution Logic.Institution
open scoped Silmaril.SSA.LabelSyntax

universe u

variable {S : Sig} {ε : Eff}

/-- Take the dispatch continuation before embedding in EEC†. -/
def viaLabels (ε : Eff) :
    Inst.CoHom ((Freyd.iter ε).inFamily Enriched.setWorld.{u}).inst Enriched.monadicCmp.{u}.inst :=
  (Freyd.C Enriched.setWorld ε).comp Enriched.setLabel

variable (T : StrongElgotMonad (Type u)) (I : Interp S T.toIndexedElgotFreyd)

/-- Both effects implement the same primitives. -/
def common : (Enriched.monadicCmp.{u}.room S).Mod :=
  ⟨⟨⟨T⟩, Enriched.expand T I⟩⟩

theorem direct_reduct :
    ((Enriched.setDirect ε).ρ.app S).mod.obj (common T I) = ⟨⟨⟨T⟩, I⟩⟩ :=
  congrArg (fun J => CategoryTheory.Discrete.mk (Sigma.mk (ULift.up T) J)) (Enriched.expand_direct T I)

theorem same_reduct :
    ((Enriched.setDirect ε).ρ.app S).mod.obj (common T I) =
      ((viaLabels ε).ρ.app S).mod.obj (common T I) :=
  congrArg (fun J => CategoryTheory.Discrete.mk (Sigma.mk (ULift.up T) J))
    ((Enriched.expand_direct T I).trans (Enriched.expand_label T I).symm)

/-- This also applies after a change of vocabulary in the local link. -/
theorem same_test (s : Sentence (direct ε) S) :
    (Enriched.monadicCmp.room S).Sat (common T I) (((Enriched.setDirect ε).ρ.app S).sen s) ↔
      (Enriched.monadicCmp.room S).Sat (common T I) (((viaLabels ε).ρ.app S).sen s) := by
  erw [(Enriched.setDirect ε).satisfaction, (viaLabels ε).satisfaction, same_reduct]
  rfl

/-- A false optimization. An infinite repeat cannot be replaced by its unit seed. -/
example : Examples.spin.lhs = (iter% [] { loop x := (); inr(()) } : Tm Examples.bits .imp [] .unit) := rfl

def witness : (Enriched.monadicCmp.{0}.room Examples.bits).Mod :=
  common TypeModel.powerset (Examples.bitInterp.map TypeModel.relEquiv)

theorem reject_direct :
    ¬ (Enriched.monadicCmp.room Examples.bits).Sat witness
        (((Enriched.setDirect .imp).ρ.app Examples.bits).sen Examples.spin.native) := by
  erw [(Enriched.setDirect .imp).satisfaction, witness, direct_reduct]
  exact Examples.diverges

theorem reject_via_labels :
    ¬ (Enriched.monadicCmp.room Examples.bits).Sat witness
        (((viaLabels .imp).ρ.app Examples.bits).sen Examples.spin.native) :=
  fun h => reject_direct ((same_test _ _ Examples.spin.native).mpr h)

end Silmaril.SSA.InstitutionAtlas.Effects
