module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Defs
import Silmaril.SSA.SeaOfNodes.GCM.Dominance.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Proofs

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (OpSignature)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {cfg : Cfg Op Label Input Result} {blocks : List (Target Label)}

private theorem mem_allIx (i : Ix blocks) : i ∈ allIx blocks := by
  cases i with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem index_of_mem_vertices {b : BlockId Label}
    (listed : b ∈ NaturalLoop.vertices blocks) : ∃ i : Ix blocks, i.toBlockId = b := by
  rcases List.mem_cons.mp listed with rfl | member
  · exact ⟨none, rfl⟩
  · obtain ⟨target, targetMember, identity⟩ := (List.mem_map (f := some) (l := blocks)).mp member
    obtain ⟨i, getTarget⟩ := List.mem_iff_get.mp targetMember
    exact ⟨some i, (congrArg some getTarget).trans identity⟩

variable [DecidableEq (Target Label)]

theorem mark_of_indexedEntryPath {state : State blocks}
    (fixed : transfer cfg blocks state = state) {i : Ix blocks}
    (path : IndexedEntryPath cfg blocks i) : state i = true := by
  induction path with
  | entry => exact (congrFun fixed none).symm
  | @step src dst _ edge ih =>
    rw [← congrFun fixed (some dst)]
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨src, mem_allIx src, Bool.and_eq_true_iff.mpr ⟨ih, edge⟩⟩))

theorem indexedEntryPath_of_least {state : State blocks}
    (least : IsLeast {x | transfer cfg blocks x = x} state) {i : Ix blocks}
    (marked : state i = true) : IndexedEntryPath cfg blocks i := by
  classical
  let pathState : State blocks := fun j => decide (IndexedEntryPath cfg blocks j)
  have fixed : transfer cfg blocks pathState = pathState := by
    funext j
    cases j with
    | none => exact (decide_eq_true IndexedEntryPath.entry).symm
    | some dst =>
      apply Bool.eq_iff_iff.mpr
      simp only [transfer, pathState, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro (path | ⟨src, _, path, edge⟩)
        · exact path
        · exact path.step edge
      · exact Or.inl
  have bound : state ≤ pathState := least.2 fixed
  have pathMarked : true ≤ pathState i := by simpa only [marked] using (Pi.le_def.mp bound) i
  exact of_decide_eq_true (Bool.eq_true_of_true_le pathMarked)

private theorem reachable_of_indexedEntryPath {i : Ix blocks}
    (path : IndexedEntryPath cfg blocks i) : GCM.Reachable cfg i.toBlockId := by
  induction path with
  | entry => exact ⟨[none], .entry⟩
  | @step src dst _ edge ih =>
    obtain ⟨past, path⟩ := ih
    obtain ⟨slot, actual⟩ := (Dominance.hasEdge_iff src.toBlockId (blocks.get dst)).mp edge
    exact ⟨_, path.step slot actual⟩

private theorem indexedEntryPath_of_entryPath (checked : Dominance.checkClosed cfg blocks = true)
    {b : BlockId Label} {past : List (BlockId Label)} (path : EntryPath cfg b past) :
    ∀ {i : Ix blocks}, i.toBlockId = b → IndexedEntryPath cfg blocks i := by
  induction path with
  | entry =>
    intro i identity
    cases i with
    | none => exact .entry
    | some _ => cases identity
  | @step src prior dst previous slot actual ih =>
    intro i identity
    cases i with
    | none => cases identity
    | some k =>
      have target : blocks.get k = dst := Option.some.inj identity
      obtain ⟨j, source⟩ := index_of_mem_vertices (Dominance.path_endpoint_mem checked previous)
      refine .step (ih source) ((Dominance.hasEdge_iff j.toBlockId (blocks.get k)).mpr ⟨slot, ?_⟩)
      simpa only [source, target] using actual

theorem indexedEntryPath_iff_reachable (checked : Dominance.checkClosed cfg blocks = true)
    {i : Ix blocks} {b : BlockId Label} (target : i.toBlockId = b) :
    IndexedEntryPath cfg blocks i ↔ GCM.Reachable cfg b := by
  constructor
  · intro path
    simpa only [target] using reachable_of_indexedEntryPath path
  · rintro ⟨past, path⟩
    exact indexedEntryPath_of_entryPath checked path target

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Proofs
