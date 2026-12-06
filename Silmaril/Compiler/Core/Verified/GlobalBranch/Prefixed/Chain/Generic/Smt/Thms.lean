module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.RC11.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainGenericSmt

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)}

/-- The actual pinned base and ordinary CAT checks on the fixed metadata. -/
theorem Checked.liftPasses (g : Checked a l tid) (bounds : ReadBounds a l)
    (pass : Passes (a.fixed tid) w) : Passes (g.metadata.fixed (valuation a)) (g.lift w) :=
  pinnedPassesProof g bounds pass

/-- For the chosen lift, the only remaining gate is the pinned base check.
This equivalence does not require `ReadBounds` or assert UNSAT on rejection. -/
theorem Checked.liftModel_holds_iff (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    g.script.Holds (g.liftModel w) ↔
      BaseWitness.checkPreexec (preexec a l tid) (valuation a) (g.candidate (g.lift w)).witness = true :=
  liftScriptIffProof g pass

/-- Constructive satisfaction of the repository's Preexec witness script. -/
theorem Checked.liftSatisfies (g : Checked a l tid) (bounds : ReadBounds a l)
    (pass : Passes (a.fixed tid) w) : g.script.Holds (g.liftModel w) :=
  liftScriptProof g bounds pass

/-- Only the two active read selectors are related to the local rank sources. -/
theorem Checked.liftModelRf (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    g.liftModel w (name (g.rankVertex a.guardRank).val) = .int (rankId a.guardSource) ∧
      g.liftModel w (name (g.rankVertex a.resultRank).val) = .int (rankId a.armRank) := liftModelRfProof g pass

/-- The constructed SMT model, the fixed scalar operands and the cached
race-free extraction all use the same lifted choices. -/
theorem Checked.liftSmtExtraction (g : Checked a l tid) (bounds : ReadBounds a l)
    (pass : Passes (a.fixed tid) w) (display : Bool) :
    g.script.Holds (g.liftModel w) ∧
    (g.liftModel w (name (g.rankVertex a.guardRank).val) = .int (rankId a.guardSource) ∧
      g.liftModel w (name (g.rankVertex a.resultRank).val) = .int (rankId a.armRank)) ∧
    (g.values.readResult (g.rankVertex a.guardRank) = some (valuation a).guard ∧
      g.values.storePayload (g.rankVertex a.guardSource) = some (valuation a).guard ∧
      g.values.readResult (g.rankVertex a.resultRank) = some (valuation a).result ∧
      g.values.storePayload (g.rankVertex a.armRank) = some (valuation a).result) ∧
    ∃ view, g.extractCached (g.lift w) display = .ok (.execution view) ∧ view.raceFree = true ∧
      (rankId a.guardSource,rankId a.guardRank) ∈ view.witness.rf ∧
      (rankId a.armRank,rankId a.resultRank) ∈ view.witness.rf :=
  ⟨g.liftSatisfies bounds pass, g.liftModelRf pass, g.liftOperands pass, g.liftExtraction bounds pass display⟩

/-- Decode any satisfying assignment to a passing pinned candidate. This
statement does not identify its choices with a local witness or infer a Raw run. -/
theorem Checked.decodeScript (g : Checked a l tid) (display : Bool) {ρ : Silmaril.Logic.Smt.Model}
    (h : g.script.Holds ρ) :
    ∃ (hr : @InRange (ids (preexec a l tid)).length ρ) (view : GenericExtraction.ExecutionView),
      Represents ρ (WitnessSmt.decode ρ hr) ∧ Passes (g.metadata.fixed (valuation a)) (WitnessSmt.decode ρ hr) ∧
        g.extractCached (WitnessSmt.decode ρ hr) display = .ok (.execution view) :=
  decodeScriptProof g display h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
