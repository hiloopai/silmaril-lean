module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.ITree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithPairReturns.ITree.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureITree

/-! # Effect order of the generated pair of calls -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree

open Silmaril Silmaril.Isotope Silmaril.Isotope.LambdaSSA
open Paper.TypeCategory.ITree.Reflection
open Paper.Extension.Singleton.Generation (Generated)
open Paper.WithPairReturns.ITree (Operand Result expected)
open Semantics.Interaction Semantics.Interaction.Typed

attribute [local instance] typeModel categoricalInstructions

theorem pairArrow_generated : Generated (WithPairReturns.Eqv (τ := Ty Atom) (Φ := Op) false) pairArrow :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureITree.pairArrow_generated

/-- `poll` runs before `query` and both receive the original operand. -/
theorem pairArrow_visible (x : Operand) : (interpretation.map pairArrow).of x = expected x :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureITree.pairArrow_visible x

/-- No query-first run agrees with the generated arrow. -/
theorem query_is_not_first (x : Operand) (k : Sum Nat Nat → TreeModel Result) :
    (interpretation.map pairArrow).of x ≠ Silmaril.Elgot.ITree.vis (.request .query x.down) k :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureITree.query_is_not_first x k

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.ITree
