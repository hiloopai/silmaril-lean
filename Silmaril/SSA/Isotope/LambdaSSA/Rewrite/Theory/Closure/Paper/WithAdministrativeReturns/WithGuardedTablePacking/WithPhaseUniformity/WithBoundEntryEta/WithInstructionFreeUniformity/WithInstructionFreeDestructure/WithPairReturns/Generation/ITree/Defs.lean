module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithPairReturns.ITree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Defs

/-! # The visible pair of calls in the destructure closure with pair returns

The fixture of `Paper.WithPairReturns.ITree` returns the pair of a `poll`
and a `query` call on the same operand. Here the same region is read in the
opt-in closure and interpreted in the same interaction-tree model.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree

open Silmaril Silmaril.Isotope Silmaril.Isotope.LambdaSSA
open CategoryTheory
open Paper.TypeCategory.ITree.Reflection
open Paper.Extension.Singleton (ofType ofRegion)
open Paper.WithPairReturns.ITree (call_typed)
open CfgEta.TypeCategory (returnRegion_typed)
open Semantics.Interaction Semantics.Interaction.Typed
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)

attribute [local instance] typeModel categoricalInstructions

local notation "E" => WithPairReturns.Eqv (τ := Ty Atom) (Φ := Op) false
local notation "J" => typeJ (m := TreeModel)
local notation "M" => Semantics.Categorical.ofMonadicTypeModel (τ := Ty Atom)

/-- `(poll x, query x)` returned in the opt-in closure. -/
def pairArrow : ofType E payload ⟶ ofType E (product Output Output) :=
  ofRegion E (returnRegion_typed (.pair (call_typed .poll) (call_typed .query)))

/-- The descended interpretation of the opt-in closure, sound by `eqvDenotes`. -/
noncomputable def interpretation : Paper.Extension.Singleton.TypeCategory E ⥤ Kleisli (ofTypeMonad TreeModel) :=
  letI := regionTypingCoherent raw compatible
  Paper.Extension.Singleton.denoteFunctor J M (fun _ _ => ⟨rfl, rfl⟩)
    (WithPairReturns.eqvDenotes false J M (fun _ _ => ⟨rfl, rfl⟩))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree
