module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.ITree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithPairReturns.ITree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration

/-! # Left-to-right order of the generated pair of calls -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureITree

open Silmaril Silmaril.Isotope Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Paper.WithPairReturns.ITree (Operand Result expected)
open CategoryTheory
open Paper.TypeCategory.ITree.Reflection
open Paper.Extension.Singleton.Generation (Generated)
open Semantics.Interaction Semantics.Interaction.Typed
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns (PairCallTerm)

attribute [local instance] typeModel categoricalInstructions

local notation "E" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Eqv (τ := Ty Atom) (Φ := Op) false

theorem pairArrow_generated : Generated E Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree.pairArrow :=
  PairDestructureGeneration.generated_return false
    (PairCallTerm.pair (.call Op.poll (.var (i := 0) rfl)) (.call Op.query (.var (i := 0) rfl)))

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)
open CfgEta.TypeCategory (returnRegion_typed)
open Paper.WithPairReturns.ITree (call_typed)

local notation "J" => typeJ (m := TreeModel)
local notation "M" => Semantics.Categorical.ofMonadicTypeModel (τ := Ty Atom)

set_option backward.isDefEq.respectTransparency false in
/-- Both interpretations run the same native denotation of the returned pair. -/
theorem pairArrow_of (x : Operand) :
    (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree.interpretation.map Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree.pairArrow).of x =
      (Paper.WithPairReturns.ITree.interpretation.map Paper.WithPairReturns.ITree.pairArrow).of x := by
  let := regionTypingCoherent raw compatible
  let hr := returnRegion_typed (.pair (call_typed .poll) (call_typed .query))
  change ((Paper.Extension.Singleton.denoteFunctor J M (fun _ _ => ⟨rfl, rfl⟩)
      (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.eqvDenotes false J M (fun _ _ => ⟨rfl, rfl⟩))).map
        (Paper.Extension.Singleton.ofRegion E hr)).of x =
    ((Paper.Extension.Singleton.denoteFunctor J M (fun _ _ => ⟨rfl, rfl⟩)
      (Paper.WithPairReturns.joined_seedDenotes J M (fun _ _ => ⟨rfl, rfl⟩) false)).map
        (Paper.Extension.Singleton.ofRegion (Paper.WithPairReturns.JoinedStep (τ := Ty Atom) (Φ := Op) false) hr)).of x
  rw [Paper.Extension.Singleton.denoteFunctor_map_ofRegion, Paper.Extension.Singleton.denoteFunctor_map_ofRegion]
  rfl

/-- In the generated arrow of the opt-in closure, poll runs before query and
both calls receive the original operand. -/
theorem pairArrow_visible (x : Operand) :
    (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree.interpretation.map Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree.pairArrow).of x =
      expected x :=
  (pairArrow_of x).trans (Paper.WithPairReturns.ITree.pairArrow_visible x)

/-- The run is not query-first, so the reverse sequencing would change the observation. -/
theorem query_is_not_first (x : Operand) (k : Sum Nat Nat → TreeModel Result) :
    (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree.interpretation.map Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree.pairArrow).of x ≠
      Silmaril.Elgot.ITree.vis (.request .query x.down) k :=
  (pairArrow_of x) ▸ Paper.WithPairReturns.ITree.query_is_not_first x k

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureITree
