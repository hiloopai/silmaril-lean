module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Ensures Payload Table activatedView)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open TagView (viewByte)
open TagView.Mixed (activateKind writeByte byteAt)
open Iris Iris.Std Iris.Std.PartialMap

attribute [local instance] lexOrd

theorem projected_ensures {layout : Sparse.Layout} {table : CallResource.Table}
    {call : CallId} {payload : Payload} {loc : Location} {tag : Sparse.NumericTag}
    (found : get? table call = some payload) (ensures : Ensures payload tag loc) :
    ∃ entries, callProjection layout table call = some entries ∧
      (layout.path loc.1 tag, loc) ∈ entries := by
  obtain ⟨locations, atTag, atByte⟩ := ensures
  rw [callProjection, found]
  refine ⟨_, rfl, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(tag, locations), LawfulFiniteMap.toList_get.mpr atTag, ?_⟩
  exact List.mem_map.mpr ⟨(loc, .ensuringAccess .strongly), LawfulFiniteMap.toList_get.mpr atByte, rfl⟩

private theorem writeItem_metadata {calls : List CallId} {via : Tag} {offs : List Int}
    {a b : Sparse.Item} (actual : ProtectedWrite.writeItem calls via offs a = some b) :
    a.info = b.info := by
  unfold ProtectedWrite.writeItem at actual
  split at actual
  · cases actual; rfl
  · contradiction

private theorem write_metadata {calls : List CallId} {loc : Location} {tag : Sparse.NumericTag}
    {tree next : Sparse.Tree} (actual : ProtectedWrite.write tree calls ⟨loc, tag, 1⟩ = some next) :
    tree.map Sparse.Item.info = next.map Sparse.Item.info := by
  unfold ProtectedWrite.write at actual
  simp only [Nat.one_ne_zero, ↓reduceIte] at actual
  cases found : tree.find? (fun item => item.info.tag == tag) with
  | none => simp [found] at actual
  | some writer =>
    have run : tree.mapM (ProtectedWrite.writeItem calls writer.info.path (⟨loc, tag, 1⟩ : Sparse.Place).offsets) =
        some next := by simpa [found] using actual
    have aligned := List.mapM_eq_some_iff_forall₂.mp run
    clear run actual found
    induction aligned with
    | nil => rfl
    | cons step _ ih => simp only [List.map_cons, writeItem_metadata step, ih]

theorem literal_write_layout {program : Program} {s s' : Sparse.State} {loc : Location}
    {tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Example18.Thread}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer value])) tail) out s') :
    s'.blocks.layout = s.blocks.layout := by
  obtain ⟨_, _, _, _, found, run, rfl⟩ := Activation.literal_store_step_iff.mp actual
  funext b
  by_cases same : b = loc.1
  · subst b
    simp [Sparse.Blocks.layout, replaceBlock, found, write_metadata run]
  · simp [Sparse.Blocks.layout, replaceBlock, same]

private theorem private_projection {layout : Sparse.Layout} {table : CallResource.Table}
    {tags : TagView.Table} {mt : HeapView.Map} {tag : Sparse.NumericTag} {loc : Location}
    {value : Int} (reserved : get? tags tag = some .reserved) {l : Location}
    (old : (activatedView (heapletProjection layout tags mt) (layout.path loc.1 tag) loc).privateAt
      (callProjection layout table) l) :
    (heapletProjection layout (activateKind tags tag) (writeByte mt tag loc (.integer value))).privateAt
      (callProjection layout table) l := by
  have keep {other : Sparse.NumericTag} (apart : tag ≠ other) :
      viewByte (writeByte mt tag loc (.integer value)) other l = viewByte mt other l := by
    have keyNe : (tag, loc.1) ≠ (other, l.1) := fun h => apart (congrArg Prod.fst h)
    simp only [viewByte, writeByte, get?_insert_ne keyNe]
  rcases old with localAt | ⟨call, path, entries, active, lookup, member⟩
  · obtain ⟨other, kind, represented⟩ := localAt
    have apart : tag ≠ other := by
      rintro rfl
      rw [reserved] at kind
      contradiction
    exact .inl ⟨other, (TagView.Mixed.kind_untouched (Ne.symm apart)).trans kind,
      by rwa [keep apart]⟩
  · refine .inr ⟨call, path, entries, ?_, lookup, member⟩
    rcases active with ⟨other, pathEq, kind, represented⟩ | ⟨rfl, rfl⟩
    · have apart : tag ≠ other := by
        rintro rfl
        rw [reserved] at kind
        contradiction
      exact ⟨other, pathEq, (TagView.Mixed.kind_untouched (Ne.symm apart)).trans kind, by rwa [keep apart]⟩
    · exact ⟨tag, rfl, TagView.Mixed.kind_activated, by
        simp [viewByte, writeByte, byteAt, get?_insert_eq rfl]⟩

theorem restore_projection {scalar : OpenCall.ScalarRel} {table : CallResource.Table}
    {tags : TagView.Table} {mt : HeapView.Map} {s t s' t' : Sparse.State}
    {call : CallId} {payload : Payload} {loc : Location} {tag : Sparse.NumericTag}
    {sourceProgram targetProgram : Program} {sourceValue targetValue : Int}
    {sourceTail targetTail : Source.Expr} {sourceOut targetOut : Example18.Thread}
    (held : StateRel scalar (heapletProjection s.blocks.layout tags mt) (callProjection s.blocks.layout table) t s)
    (found : get? table call = some payload) (ensures : Ensures payload tag loc)
    (reserved : get? tags tag = some .reserved)
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t') :
    StateRel scalar (heapletProjection s'.blocks.layout (activateKind tags tag)
      (writeByte mt tag loc (.integer targetValue))) (callProjection s'.blocks.layout table) t' s' := by
  obtain ⟨_, entry, member⟩ := projected_ensures found ensures
  have restored := CallResource.state_after_activation held entry member sourceStep targetStep
  rw [literal_write_layout sourceStep]
  refine { restored with heap := ?_ }
  intro l allocated
  exact (restored.heap l allocated).imp id (private_projection reserved)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
