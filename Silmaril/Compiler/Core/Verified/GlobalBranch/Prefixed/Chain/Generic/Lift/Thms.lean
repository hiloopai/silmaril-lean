module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainGenericLift
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec PreexecCat WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)}

theorem Checked.liftRf (g : Checked a l tid) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    (g.lift w).rf (g.rankVertex r) = g.rankVertex (w.rf r) := liftRfProof g r act rd

theorem Checked.liftRf_not_create (g : Checked a l tid) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    (g.lift w).rf (g.rankVertex r) ≠ g.inventory.vertex 0 := by
  rw [g.liftRf r act rd]
  intro h
  have := congrArg Fin.val h
  exact Nat.noConfusion this

theorem Checked.liftClock_create (g : Checked a l tid) : (g.lift w).clock (g.inventory.vertex 0) = 0 := rfl

theorem Checked.liftClock_rank (g : Checked a l tid) (r : Rank a.rows.length) :
    (g.lift w).clock (g.rankVertex r) = (r.val : Int) + 1 := rfl

theorem Checked.liftClock_lt (g : Checked a l tid) (r s : Rank a.rows.length) :
    (g.lift w).clock (g.rankVertex r) < (g.lift w).clock (g.rankVertex s) ↔ r < s := by
  rw [g.liftClock_rank,g.liftClock_rank]
  change (r.val : Int) + 1 < (s.val : Int) + 1 ↔ r.val < s.val
  omega

/-- Lift any accepted local witness to the existing pinned base check. The
supplied model-side read bounds and same-span certificate are used, not a
claim about the allocator or the installed upstream SMT terms. -/
theorem Checked.liftBase (g : Checked a l tid) (bounds : ReadBounds a l) (pass : Passes (a.fixed tid) w) :
    BaseWitness.checkPreexec (preexec a l tid) (valuation a) (g.candidate (g.lift w)).witness = true :=
  basePassProof g bounds pass

theorem Checked.liftValues (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    let z := prefixValue a.carrier (a.fixed tid) r
    g.values.readResult (g.rankVertex r) = some z ∧
      g.values.storePayload ((g.lift w).rf (g.rankVertex r)) = some z := liftValuesProof g pass r act rd

theorem guardRankRole (a : Ranked.Projection q slot) (tid : Nat) :
    (a.fixed tid).active a.guardRank = true ∧ ((a.fixed tid).kind a.guardRank).isRead = true :=
  guardRoleProof a tid

theorem Checked.liftReadSources (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    (g.lift w).rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
      (g.lift w).rf (g.rankVertex a.resultRank) = g.rankVertex a.armRank := by
  have gr := guardRoleProof a tid
  have rr := resultRoleProof a tid
  exact ⟨(g.liftRf _ gr.1 gr.2).trans (congrArg g.rankVertex (a.readSources pass).1),
    (g.liftRf _ rr.1 rr.2).trans (congrArg g.rankVertex (a.readSources pass).2)⟩

theorem Checked.liftRfEdges (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    (g.candidate (g.lift w)).witness.rf (g.rankVertex a.guardSource) (g.rankVertex a.guardRank) = true ∧
      (g.candidate (g.lift w)).witness.rf (g.rankVertex a.armRank) (g.rankVertex a.resultRank) = true := by
  have gr := guardRoleProof a tid
  have rr := resultRoleProof a tid
  exact ⟨(a.readSources pass).1 ▸ rfEdgeProof g w _ gr.1 gr.2,
    (a.readSources pass).2 ▸ rfEdgeProof g w _ rr.1 rr.2⟩

theorem Checked.liftOperands (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    g.values.readResult (g.rankVertex a.guardRank) = some (valuation a).guard ∧
    g.values.storePayload (g.rankVertex a.guardSource) = some (valuation a).guard ∧
    g.values.readResult (g.rankVertex a.resultRank) = some (valuation a).result ∧
    g.values.storePayload (g.rankVertex a.armRank) = some (valuation a).result := liftOperandsProof g pass

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
