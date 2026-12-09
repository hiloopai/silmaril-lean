module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms
import Silmaril.Cerberus.Bmc.SameLoc.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec PreexecCat ConcreteRC11 WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

theorem vertexIdProof (i : Inventory a l tid) (v : Fin (a.rows.length+2)) :
    actionId (preexec a l tid) (i.vertex v) = v.val := by
  have get (xs : List ActionId) (eq : xs = List.range (a.rows.length+2)) (j : Nat) (h : j < xs.length) : xs[j] = j := by
    subst xs
    exact List.getElem_range h
  exact get _ i.ids_eq v.val (i.vertex v).isLt

theorem uniqueIdsProof (i : Inventory a l tid) : idsUnique (preexec a l tid) := by
  unfold idsUnique
  rw [i.ids_eq]
  exact List.nodup_range

theorem partitionProof (g : Checked a l tid) : g.metadata.checkPartition = true := by
  unfold PreexecSmt.Metadata.checkPartition ConcreteRC11.Candidate.checkPartition
  apply List.all_eq_true.mpr
  intro v _
  let j := v.cast g.inventory.width
  have ve : g.inventory.vertex j = v := rfl
  have idEq : actionId (preexec a l tid) v = j.val := ve ▸ vertexIdProof g.inventory j
  have init : ((preexec a l tid).initialActions.any fun x => x.id == actionId (preexec a l tid) v) = (0 == j.val) := by
    rw [idEq]
    change ((preexec a l tid).initialActions.any ((· == j.val) ∘ Action.id)) = _
    rw [← List.any_map,g.inventory.initial_eq]
    simp
  rw [init]
  change (((describe a tid j).thread == Thread.initial) == (0 == j.val)) = true
  refine Fin.cases ?_ (fun r => ?_) j
  · rfl
  · simp [describe]

theorem activeOrdinaryProof (i : Inventory a l tid) (r : Rank a.rows.length) :
    activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) (i.vertex r.succ)) = (a.fixed tid).active r := by
  rw [vertexIdProof]
  exact i.active_eq r.succ

theorem locationProof (g : Checked a l tid) (v w : Vertex (preexec a l tid)) :
    SameLoc.Equations (g.inventory.locKind v) (g.inventory.locKind w) l.evaluated.span l.evaluated.span (g.loc v w) :=
  (SameLoc.build_eq_some_iff _ _ _).mp g.location_eq v w

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
