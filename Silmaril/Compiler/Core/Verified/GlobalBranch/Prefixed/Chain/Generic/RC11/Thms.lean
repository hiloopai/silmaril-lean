module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.RC11.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainGenericRC11

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec PreexecCat WitnessSmt RankedReplay Cat
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Core.Dynamics.Program} {seed : Mem.Concrete.State} {base : Core.Dynamics.Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)} {display : Bool}

/-- No raw pinned `po` edge touches Create or targets the initializer store. -/
theorem Inventory.poEndpoints (i : Inventory a l tid) {x y : ActionId} (h : rawB (preexec a l tid).po x y = true) :
    1 ≤ x ∧ 2 ≤ y := poEndsProof i h

/-- Separate from local ordinary order: the explicit initializer store
precedes every reader action in raw pinned `po`, including the inactive arm. -/
theorem Checked.initializerPo (g : Checked a l tid) (r : Rank a.rows.length) (nr : r ≠ 0) :
    (g.liftEnv w display).rel .po (g.rankVertex 0) (g.rankVertex r) = true := initializerPoProof g r nr

theorem Inventory.guardedCtrl (i : Inventory a l tid) (x y : ActionId) :
    guardedB (preexec a l tid) (preexec a l tid).ctrl (valuation a) x y = true ↔
      activeB (preexec a l tid) (valuation a) x = true ∧ activeB (preexec a l tid) (valuation a) y = true ∧
        x = rankId a.guardRank ∧ (y = rankId a.yesRank ∨ y = rankId a.noRank) := guardedCtrlProof i x y

theorem Checked.liftForm (g : Checked a l tid) (v : Vertex (preexec a l tid)) :
    ((g.candidate (g.lift w)).event v).form = .load .na ∨ ((g.candidate (g.lift w)).event v).form = .store .na :=
  formProof g v

theorem Checked.liftForward (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (display : Bool) :
    RC11.ForwardInputs (g.liftEnv w display) := forwardProof g pass display

/-- The five pinned checks in order: `coh`, `atomic1`, `atomic2`, `sc`, `sb_rf`. -/
theorem Checked.liftChecks (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (display : Bool) :
    Cat.Cached.evalChecks (g.liftEnv w display) Cat.RC11.program = .ok [true,true,true,true,true] :=
  pinnedChecksProof g pass display

/-- Both named ordinary consistency and the separate race observation for
the exact pinned program, using the cache-equivalent evaluator. -/
theorem Checked.liftReport (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (display : Bool) :
    ∃ r, Cat.Cached.run (g.liftEnv w display) Cat.RC11.program = .ok r ∧
      r.consistent = true ∧ r.ub = [("race",[])] := pinnedReportProof g pass display

/-- The full cached checker, including partition/base checking and extraction. -/
theorem Checked.liftExtraction (g : Checked a l tid) (bounds : ReadBounds a l)
    (pass : Passes (a.fixed tid) w) (display : Bool) :
    ∃ view, g.extractCached (g.lift w) display = .ok (.execution view) ∧ view.raceFree = true ∧
      (rankId a.guardSource,rankId a.guardRank) ∈ view.witness.rf ∧
      (rankId a.armRank,rankId a.resultRank) ∈ view.witness.rf :=
  cachedExecutionProof g bounds pass display

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
