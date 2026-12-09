module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainGeneric
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec PreexecCat ConcreteRC11 WitnessSmt RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

theorem Inventory.vertexId (i : Inventory a l tid) (v : Fin (a.rows.length+2)) :
    actionId (preexec a l tid) (i.vertex v) = v.val := vertexIdProof i v

theorem Inventory.uniqueIds (i : Inventory a l tid) : idsUnique (preexec a l tid) := uniqueIdsProof i

/-- This map is defined on the whole static carrier, including the untaken
alternative. A distinct initial vertex precedes its image. -/
theorem Inventory.rankId (i : Inventory a l tid) (r : Rank a.rows.length) :
    actionId (preexec a l tid) (i.vertex r.succ) = Generic.rankId r := i.vertexId r.succ

theorem rankId_injective {n : Nat} : Function.Injective (@rankId n) := by
  intro a b eq
  exact Fin.ext (Nat.add_right_cancel eq)

theorem Inventory.rankPath (i : Inventory a l tid) (r : Rank a.rows.length) :
    i.path (i.vertex r.succ) = a.path r := rfl

theorem Inventory.createPath (i : Inventory a l tid) : i.path (i.vertex 0) = (.initializer,Stage.path .create) := rfl

theorem Inventory.rankEvent (i : Inventory a l tid) (r : Rank a.rows.length) :
    i.event (i.vertex r.succ) = ⟨.ordinary tid,formOf (a.carrier.op r)⟩ := rfl

theorem Inventory.createEvent (i : Inventory a l tid) : i.event (i.vertex 0) = ⟨.initial,.store .na⟩ := rfl

theorem Inventory.rankActivity (i : Inventory a l tid) (r : Rank a.rows.length) :
    activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) (i.vertex r.succ)) = (a.fixed tid).active r :=
  activeOrdinaryProof i r

theorem Inventory.ordinaryActive (i : Inventory a l tid) (r : Rank a.rows.length) (noninit : r ≠ 0) :
    r ∈ Carrier.rows (a.fixed tid) ↔ activeB (preexec a l tid) (valuation a) (Generic.rankId r) = true := by
  rw [← i.rankId r,i.rankActivity r]
  exact (Carrier.activeProjection.2 r).trans (by simp [noninit])

theorem Inventory.createActivity (i : Inventory a l tid) : activeB (preexec a l tid) (valuation a) 0 = true :=
  i.active_eq 0

theorem Inventory.initializerActivity (i : Inventory a l tid) : activeB (preexec a l tid) (valuation a) 1 = true :=
  i.active_eq (0 : Rank a.rows.length).succ

theorem Inventory.typedScan (_ : Inventory a l tid) : TypedBranch.sites q.body.budget [] q.source = some (a.rows.map Row.site) :=
  a.typedScan

theorem Inventory.erasedScan (_ : Inventory a l tid) : TypedBranch.sites q.body.budget [] q.body.raw = some (a.rows.map Row.site) :=
  a.erasedScan

theorem Inventory.initializerPaths (_ : Inventory a l tid) : CoreVariadic.occurrences [] p.global.shape.body =
    [((rootPath a none).2,p.global.shape.createAction),((rootPath a (some 0)).2,p.global.shape.storeAction)] :=
  a.initializerOccurrence

theorem Checked.partition (g : Checked a l tid) : g.metadata.checkPartition = true := partitionProof g

/-- These are the existing evaluated-span equations, not an identification of
BMC allocation numbers or addresses with the Raw initializer's pointer. -/
theorem Checked.sameLocation (g : Checked a l tid) (v w : Vertex (preexec a l tid)) :
    SameLoc.Equations (g.inventory.locKind v) (g.inventory.locKind w) l.evaluated.span l.evaluated.span (g.loc v w) :=
  locationProof g v w

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
