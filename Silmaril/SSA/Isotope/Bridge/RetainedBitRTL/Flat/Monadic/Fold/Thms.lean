module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Fold.Defs
public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Fold

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic

open Silmaril.Elgot.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (Result)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending renaming Trace → TaggedTrace
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree (Events)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source (small_tree)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source (tagged)

attribute [local instance] small_tree

variable {K m : Nat}

/-- The generic fold of the actual flat run gives the canonical tagged
evaluation, including pending requests and exact ordered Bit returns. -/
theorem fold_eq_tagged {g : Code K m} {t : TableRTL K m} (h : admit? g = some t) (b : Bool) :
    Interpret.fold (E := Events) (m := TaggedTrace) (A := Result) taggedHandler (Flat.run g b) =
      tagged.evaluate g.erase b :=
  Proofs.fold_eq_tagged h b

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic
