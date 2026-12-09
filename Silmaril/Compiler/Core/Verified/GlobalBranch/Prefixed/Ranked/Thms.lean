module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.PrefixedRanked
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked

open Core Core.Dynamics Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence (parentRows embed)
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row activity)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {q : Selected p} {s : CheckedSuffix q}
  {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {slot : Initializer.SlotRun p.global file seed base}

def project (s : CheckedSuffix q) (slot : Initializer.SlotRun p.global file seed base) : Projection s slot :=
  projectionProof s slot

theorem Projection.embeddings (a : Projection s slot) :
    a.rows.map Row.site = parentRows q.node.leftRows q.node.rightRows := embeddingsProof a

theorem Projection.sites (a : Projection s slot) : a.rows.map Row.site = q.rows := rowsProof a

theorem Projection.uniquePaths (a : Projection s slot) : ((a.rows.map Row.site).map Prod.fst).Nodup := by
  rw [a.embeddings]
  exact q.node.unique

theorem Projection.typedScan (a : Projection s slot) : TypedBranch.sites 129 [] q.source = some (a.rows.map Row.site) :=
  a.sites.symm ▸ q.sourceRows

theorem Projection.erasedScan (a : Projection s slot) : TypedBranch.sites 129 [] q.node.raw = some (a.rows.map Row.site) :=
  a.sites.symm ▸ q.rawRows

theorem Projection.initializerOccurrence (a : Projection s slot) :
    CoreVariadic.occurrences [] p.global.shape.body =
      [(Stage.create.path,p.global.shape.createAction),( (a.path 0).2,p.global.shape.storeAction)] :=
  p.global.shape.occurrences

theorem Projection.entrySlot (a : Projection s slot) :
    Mem.Concrete.InitializedInt.Holds slot.memory slot.id slot.addr a.carrier.initial := slot.initialized

theorem Projection.ordinaryForm (a : Projection s slot) (i : Fin a.rows.length) :
    (a.rows.get i).site.2.2 = formOf (a.carrier.op i.succ) := (a.rows.get i).form

theorem Projection.ordinaryActive (a : Projection s slot) (tid : Nat) (i : Fin a.rows.length) :
    (a.fixed tid).active i.succ = (a.rows.get i).active := rfl

/-- The selected arm is tested against the value of the checked leading store. -/
theorem Projection.activeSites (a : Projection s slot) : (a.rows.filter Row.active).map Row.site =
    [embed 0 ([0],.pos,.store .na),embed 1 (q.suffix.guardPath,.pos,.load .na),
      embed 1 ((if q.taken then q.suffix.yesPath else q.suffix.noPath),.neg,.store .na),
      embed 1 (q.suffix.resultPath,.pos,.load .na)] := activeSitesProof a

theorem Projection.activeProjection (a : Projection s slot) (tid : Nat) :
    (Carrier.rows (a.fixed tid)).Pairwise (· < ·) ∧
    ∀ i, i ∈ Carrier.rows (a.fixed tid) ↔ i ≠ 0 ∧ (a.fixed tid).active i = true :=
  Carrier.activeProjection

noncomputable def Projection.serial (a : Projection s slot) (tid : Nat) : Serial a.carrier (a.fixed tid) :=
  synthesized a.carrier (activity a.rows) tid rfl

theorem Projection.readValue (a : Projection s slot) (tid : Nat) (r : Rank a.rows.length) :
    (a.serial tid).readValue r = prefixValue a.carrier (a.fixed tid) r :=
  synthesized_readValue a.carrier (activity a.rows) tid rfl r

theorem Projection.writeValue (a : Projection s slot) (tid : Nat) (r : Rank a.rows.length) :
    (a.serial tid).writeValue r = a.carrier.payload r :=
  synthesized_writeValue a.carrier (activity a.rows) tid rfl r

theorem Projection.canonicalPasses (a : Projection s slot) (tid : Nat) :
    Passes (a.fixed tid) (canonical a.carrier (a.fixed tid)) := (a.serial tid).canonicalPasses

theorem Projection.localHolds (a : Projection s slot) (tid : Nat) :
    (script (a.fixed tid)).Holds (encode (canonical a.carrier (a.fixed tid))) :=
  (a.serial tid).canonicalHolds

theorem Projection.localSat (a : Projection s slot) (tid : Nat) : (script (a.fixed tid)).Sat :=
  (a.serial tid).canonicalSat

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked
