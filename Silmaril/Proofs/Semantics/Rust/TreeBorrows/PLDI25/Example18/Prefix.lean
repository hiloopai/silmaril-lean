module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Write
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open ProtectedWrite ProtectorEnd Write

private theorem free_steps {s : Sparse.State} {loc : Location} {via : Sparse.NumericTag}
    (localCell : LocalCell s loc via) (call : CallId) :
    Source.Steps PrefixHead 2 (freeThenExit loc via call) s (exit call) (freeCell s loc) := by
  obtain ⟨item, lookup, tag, prot, active⟩ := localCell.root
  let out := { item with entries := fun off =>
    if off = loc.2 then some ⟨.initialized, .active⟩ else item.entries off }
  have offsets : (Sparse.Place.mk loc via 1).offsets = [loc.2] := by
    simp [Sparse.Place.offsets, List.range_succ]
  have access : writeAt s.calls item.info.path item loc.2 = some ⟨.initialized, .active⟩ := by
    simp [writeAt, accessRelation, applyAccessPerm, applyAccessPermInner, afterAccessInit,
      Relation.isLocal, active, prot, protectorActive]
  have writeOne : writeItem s.calls item.info.path [loc.2] item = some out := by
    simp only [writeItem, List.all_cons, List.all_nil, Bool.and_true, access, Option.isSome_some,
      ↓reduceIte, List.mem_singleton, out]
    congr 2
    funext off
    split
    · rename_i eq
      subst off
      exact access
    · rfl
  have run : write [item] s.calls ⟨loc, via, 1⟩ = some [out] := by
    simp [write, tag, offsets, List.mapM_cons, writeOne]
  have noStrong : ∀ i ∈ [out], strongProtectorActive s.calls i.info.protector = false := by
    intro i mi
    have same := List.mem_singleton.mp mi
    subst i
    simp [out, prot, strongProtectorActive]
  refine ⟨.letE none (.val [.poison]) (exit call), freeCell s loc, ?_,
    exit call, freeCell s loc, ?_, rfl, rfl⟩
  · exact ⟨[.letRhs none (exit call)], _, _, rfl, rfl, .headImpure
      (.deallocBS localCell.cell) (.deallocIS lookup run noStrong)⟩
  · exact ⟨[], _, _, rfl, rfl, .letPS rfl⟩

theorem free_wf {s : Sparse.State} {loc : Location}
    (wf : Source.StateWF s) (cell : SingletonCell s.heap loc) : Source.StateWF (freeCell s loc) := by
  let next := freeCell s loc
  have oldBlock {b : Block} {tree : Sparse.Tree} (h : next.blocks b = some tree) :
      b ≠ loc.1 ∧ s.blocks b = some tree := by
    by_cases same : b = loc.1 <;> simp_all [next, freeCell]
  have oldLayout {b : Block} {infos : List Sparse.ItemInfo} (h : next.blocks.layout b = some infos) :
      s.blocks.layout b = some infos := by
    by_cases same : b = loc.1 <;> simp_all [next, freeCell, Sparse.Blocks.layout]
  have oldHeap (b : Block) (off : Int) (different : b ≠ loc.1) :
      next.heap (b, off) = s.heap (b, off) := by
    have neq : (b, off) ≠ loc := fun h => different (congrArg Prod.fst h)
    simp [next, freeCell, neq]
  have empty (off : Int) : next.heap (loc.1, off) = none := by
    by_cases h : off = loc.2
    · simp [next, freeCell, h]
    · have absent := Option.not_isSome_iff_eq_none.mp (fun present => h ((cell off).mp present))
      simp [next, freeCell, absent]
  have blockFinite : Sparse.FiniteSupport next.blocks.layout := by
    obtain ⟨keys, finite⟩ := wf.metadata.blocksFinite
    refine ⟨keys, ?_⟩
    intro b existsLayout
    obtain ⟨infos, h⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr existsLayout)
    exact finite b (Option.isSome_iff_ne_none.mp (Option.isSome_iff_exists.mpr ⟨infos, oldLayout h⟩))
  have heapFinite : Sparse.FiniteSupport next.heap := by
    obtain ⟨keys, finite⟩ := wf.metadata.heapFinite
    refine ⟨keys, ?_⟩
    intro l present
    by_cases h : l = loc
    · exact (present (by simp [next, freeCell, h])).elim
    · exact finite l (by simpa [next, freeCell, h] using present)
  have validMetadata : Sparse.MetadataValid next.blocks.layout next.heap next.calls next.nextTag next.nextCall := by
    refine ⟨blockFinite, heapFinite, wf.metadata.callsUnique, wf.metadata.callsFresh,
      fun b infos lookup => wf.metadata.treeValid b infos (oldLayout lookup),
      fun b c xs ys i j bx cy => wf.metadata.tagsUnique b c xs ys i j (oldLayout bx) (oldLayout cy), ?_⟩
    intro b
    by_cases same : b = loc.1
    · subst b
      have noBlock : next.blocks.layout loc.1 = none := by simp [next, freeCell, Sparse.Blocks.layout]
      simp [noBlock, empty]
    · change (next.blocks.layout b).isSome = true ↔ ∃ off, next.heap (b, off) ≠ none
      have layoutEq : next.blocks.layout b = s.blocks.layout b := by
        simp [next, freeCell, Sparse.Blocks.layout, same]
      simp only [oldHeap b _ same, layoutEq]
      exact wf.metadata.sameBlocks b
  refine {
    metadata := validMetadata
    items := fun b tree hb => wf.items b tree (oldBlock hb).2
    roots := ?_
    moreInit := fun b tree hb => wf.moreInit b tree (oldBlock hb).2
    moreActive := fun b tree hb => wf.moreActive b tree (oldBlock hb).2
    protectedParents := fun b tree hb => wf.protectedParents b tree (oldBlock hb).2
    noActiveCousins := fun b tree hb => wf.noActiveCousins b tree (oldBlock hb).2 }

  intro b tree hb root mem isRoot off
  have h := wf.roots b tree (oldBlock hb).2 root mem isRoot off
  have eq : (freeCell s loc).heap (b, off) = s.heap (b, off) := oldHeap b off (oldBlock hb).1
  simp only [eq] at h ⊢
  exact h

theorem free_preserves_wf {s : Sparse.State} {loc : Location}
    (wf : Source.StateWF s) (cell : SingletonCell s.heap loc) : Source.StateWF (freeCell s loc) :=
  free_wf wf cell

private theorem free_retag {s : Sparse.State} {loc localLoc : Location} {call : CallId} {tag : Tag}
    (separate : localLoc.1 ≠ loc.1) (retag : ActivatedRetag s call tag loc) :
    ActivatedRetag (freeCell s localLoc) call tag loc := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tree, item, lookup, mem, path, prot, active⟩ := retag.active
    exact ⟨tree, item, by simpa [freeCell, Ne.symm separate] using lookup, mem, path, prot, active⟩
  · intro b tree lookup item mem off prot init
    by_cases h : b = localLoc.1
    · simp [freeCell, h] at lookup
    · exact retag.footprint b tree (by simpa [freeCell, h] using lookup) item mem off prot init

private theorem free_related {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State} {loc : Location}
    (related : StateRel scalarRel view owners target source) :
    StateRel scalarRel (view.free loc) owners (freeCell target loc) (freeCell source loc) := by
  refine ⟨?_, ?_, related.nextTag, related.nextCall, related.calls, ?_, related.live, related.uniqueOwner⟩
  · intro l
    by_cases same : l = loc <;> simp [freeCell, same, related.heapDomain]
  · intro b
    by_cases same : b = loc.1
    · simp [freeCell, same, BlockEqual]
    · simpa [freeCell, same] using related.blocks b
  · intro l present
    by_cases same : l = loc
    · simp [freeCell, same] at present
    have oldPresent : (target.heap l).isSome = true := by simpa [freeCell, same] using present
    rcases related.heap l oldPresent with pub | locProof | uniq
    · exact Or.inl (by simpa [PublicAt, freeCell, same] using pub)
    · exact Or.inr (Or.inl ⟨same, locProof⟩)
    · exact Or.inr (Or.inr uniq)

theorem store_free_publish {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc localLoc : Location} {via localTag : Sparse.NumericTag}
    (related : StateRel scalarRel view owners target source) (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) (owned : ProtectedScalar view owners source call tag loc)
    (numeric : tag.getLast? = some via) (cleanup : LocalCleanup target source loc localLoc localTag)
    (targetZero : target.heap loc = some (.integer 0)) (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ source' target',
      Source.Steps PrefixHead 4 (writeThenFree loc via localLoc localTag call) source (exit call) source' ∧
      Source.Steps PrefixHead 2 (freeThenExit localLoc localTag call) target (exit call) target' ∧
      StateRel scalarRel ((view.free localLoc).publish tag) (owners.emptyPayload call) target' source' ∧
      Published scalarRel (owners.emptyPayload call) target' source' call loc ∧
      Source.StateWF source' ∧ ActivatedRetag source' call tag loc := by
  obtain ⟨stored, steps, related', wf', retag', heap, blocks⟩ :=
    store_protected_zero related wf retag owned numeric (freeThenExit localLoc localTag call)
  have separate : loc ≠ localLoc := fun same => cleanup.separate (congrArg Prod.fst same.symm)
  have point (off : Int) : stored.heap (localLoc.1, off) = source.heap (localLoc.1, off) := by
    rw [heap]
    have neq : (localLoc.1, off) ≠ loc := by
      intro h
      have blockEq := congrArg Prod.fst h
      exact cleanup.separate blockEq
    simp [storeZero, neq]
  have blocksAtLocal := blocks localLoc.1 cleanup.separate
  have localSource : LocalCell stored localLoc localTag := by
    refine ⟨fun off => (point off).symm ▸ cleanup.sourceCell.cell off, ?_⟩
    simpa only [blocksAtLocal] using cleanup.sourceCell.root
  let source' := freeCell stored localLoc
  let target' := freeCell target localLoc
  have pub : PublicAt scalarRel target'.heap source'.heap loc := by
    intro t ht
    have tEq : t = .integer 0 := by
      simpa [target', freeCell, separate, targetZero] using ht.symm
    subst t
    exact ⟨.integer 0, by simp [source', freeCell, separate, heap, storeZero], zeroRel⟩
  obtain ⟨finalRelated, published⟩ :=
    publish_singleton (free_related (loc := localLoc) related') owned.owned pub
  refine ⟨source', target', ?_, free_steps cleanup.targetCell call, finalRelated, published,
    free_wf wf' localSource.cell, free_retag cleanup.separate retag'⟩
  obtain ⟨mid, state, first, expr, last, second, hexpr, hstate⟩ := steps
  refine ⟨mid, state, first, expr, last, second, ?_⟩
  rw [hexpr, hstate]
  exact free_steps localSource call

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix
