module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked

open Core Core.Dynamics Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row join activity)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {q : Selected p} {s : CheckedSuffix q}
  {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {slot : Initializer.SlotRun p.global file seed base}

private theorem storeFits (q : Selected p) : Mem.Concrete.IntRange q.value := by
  have h := q.store
  unfold storeValue at h
  split at h
  · split at h
    · rename_i hit
      exact (Option.some.inj h) ▸ hit.2
    · contradiction
  · contradiction

def projectionProof (s : CheckedSuffix q) (slot : Initializer.SlotRun p.global file seed base) : Projection s slot :=
  ⟨storeFits q,q.prefixRows.symm,q.suffixRows.symm⟩

theorem embeddingsProof (a : Projection s slot) :
    a.rows.map Row.site = parentRows q.node.leftRows q.node.rightRows := by
  rw [← a.prefixSites, ← a.suffixSites]
  simp only [Projection.rows,join,parentRows,List.map_append,List.map_map]
  rfl

theorem rowsProof (a : Projection s slot) : a.rows.map Row.site = q.rows := by
  rw [embeddingsProof, q.prefixRows,q.suffixRows]
  rfl

theorem activeSitesProof (a : Projection s slot) : (a.rows.filter Row.active).map Row.site =
    [embed 0 ([0],.pos,.store .na),embed 1 (q.suffix.guardPath,.pos,.load .na),
      embed 1 ((if q.taken then q.suffix.yesPath else q.suffix.noPath),.neg,.store .na),
      embed 1 (q.suffix.resultPath,.pos,.load .na)] := by
  cases h : q.taken <;> simp [Projection.rows,join,left,right,Row.under,h]

noncomputable def serialProof (a : Projection s slot) (tid : Nat) : Serial a.carrier (a.fixed tid) :=
  synthesized a.carrier (activity a.rows) tid rfl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked
