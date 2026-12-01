module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootReferent FreshEntryCall OwnersBelow PointerCell)

private def foldFresh (keys : List Location) : Block :=
  keys.foldr (fun l n => max (l.1 + 1) n) 1

private theorem above_fold {keys : List Location} {l : Location} (member : l ∈ keys) :
    l.1 < foldFresh keys := by
  induction keys with
  | nil => cases member
  | cons hd tl ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih tail) (Nat.le_max_right _ _)

private theorem fold_attained (keys : List Location) :
    foldFresh keys = 1 ∨ ∃ loc ∈ keys, foldFresh keys = loc.1 + 1 := by
  induction keys with
  | nil => exact Or.inl rfl
  | cons hd tl ih =>
    change max (hd.1 + 1) (foldFresh tl) = 1 ∨
      ∃ loc ∈ hd :: tl, max (hd.1 + 1) (foldFresh tl) = loc.1 + 1
    by_cases le : foldFresh tl ≤ hd.1 + 1
    · exact Or.inr ⟨hd, List.mem_cons_self, Nat.max_eq_left le⟩
    · rw [Nat.max_eq_right (Nat.le_of_not_ge le)]
      rcases ih with empty | ⟨loc, mem, found⟩
      · exact Or.inl empty
      · exact Or.inr ⟨loc, List.mem_cons_of_mem _ mem, found⟩

private theorem fresh_exists {heap : Sparse.Heap} (finite : Sparse.FiniteSupport heap) :
    ∃ block, FreshBlock heap block := by
  obtain ⟨keys, covers⟩ := finite
  let occupied := keys.filter (fun loc => (heap loc).isSome)
  refine ⟨foldFresh occupied, ⟨?_, ?_⟩⟩
  · intro l occupiedL
    exact above_fold (List.mem_filter.mpr ⟨covers l (Option.isSome_iff_ne_none.mp occupiedL), occupiedL⟩)
  · rcases fold_attained occupied with empty | ⟨loc, mem, attained⟩
    · exact Or.inl empty
    · exact Or.inr ⟨loc, (List.mem_filter.mp mem).2, attained⟩

private theorem fresh_positive {h : Sparse.Heap} {b : Block} (fresh : FreshBlock h b) : 0 < b := by
  rcases fresh.attained with one | ⟨l, _, next⟩
  · exact one ▸ Nat.zero_lt_succ 0
  · exact next ▸ Nat.zero_lt_succ l.1

theorem fresh_block_unique {heap : Sparse.Heap} {a b : Block}
    (ha : FreshBlock heap a) (hb : FreshBlock heap b) : a = b := by
  have le {x y : Block} (hx : FreshBlock heap x) (hy : FreshBlock heap y) : x ≤ y := by
    rcases hx.attained with one | ⟨l, present, next⟩
    · exact one ▸ fresh_positive hy
    · exact next ▸ hy.above l present
  exact Nat.le_antisymm (le ha hb) (le hb ha)

private theorem fresh_absent {h : Sparse.Heap} {b : Block} (fresh : FreshBlock h b) (off : Int) :
    h (b, off) = none := by
  apply Option.not_isSome_iff_eq_none.mp
  intro present
  exact (Nat.lt_irrefl b) (fresh.above (b, off) present)

private theorem fresh_no_block {s : Sparse.State} {b : Block} (wf : Source.StateWF s)
    (fresh : FreshBlock s.heap b) : s.blocks b = none := by
  cases h : s.blocks b with
  | none => rfl
  | some tree =>
    have present : (s.blocks.layout b).isSome = true := by simp [Sparse.Blocks.layout, h]
    obtain ⟨off, occupied⟩ := (wf.metadata.sameBlocks b).mp present
    exact (occupied (fresh_absent fresh off)).elim

private theorem fresh_transfer {t s : Sparse.Heap} {b : Block}
    (domain : ∀ l, (s l).isSome = (t l).isSome) (fresh : FreshBlock s b) : FreshBlock t b := by
  refine ⟨fun l live => fresh.above l ((domain l).trans live), ?_⟩
  rcases fresh.attained with one | ⟨loc, present, last⟩
  · exact Or.inl one
  · exact Or.inr ⟨loc, (domain loc).symm.trans present, last⟩

private theorem cell_at (s : Sparse.State) (b : Block) (v : Sparse.Scalar) :
    (withCell s b v).blocks b = some [root s.nextTag] := by simp [withCell, replaceBlock]

private theorem cell_lookup_other {s : Sparse.State} {b k : Block} {v : Sparse.Scalar}
    (ne : k ≠ b) : (withCell s b v).blocks k = s.blocks k := by
  simp [withCell, replaceBlock, ne]

private theorem cell_heap_other {s : Sparse.State} {b : Block} {l : Location} {v : Sparse.Scalar}
    (ne : l.1 ≠ b) : (withCell s b v).heap l = s.heap l := by
  have different : l ≠ (b, 0) := fun h => ne (congrArg Prod.fst h)
  simp [withCell, different]

private theorem root_valid (tag : Sparse.NumericTag) : (root tag).Valid := by
  refine ⟨⟨[0], ?_⟩, by simp [root], ?_, ?_, ?_⟩
  · intro off present
    by_cases h : off = 0 <;> simp_all [root]
  · simp [root]
  · intro off p entry
    by_cases h : off = 0
    · have eq : p = ⟨.initialized, .active⟩ := by simpa [root, h] using entry.symm
      subst p
      simp [LazyPermission.WellFormed]
    · simp [root, h] at entry
  · simp [root]

theorem state_with_cell_wf {s : Sparse.State} {b : Block} (wf : Source.StateWF s)
    (fresh : FreshBlock s.heap b) (value : Sparse.Scalar) : Source.StateWF (withCell s b value) := by
  let next := withCell s b value
  have here : next.blocks b = some [root s.nextTag] := cell_at s b value
  have layoutHere : next.blocks.layout b = some [(root s.nextTag).info] := by
    simp [Sparse.Blocks.layout, here]
  have layoutOther {k : Block} (h : k ≠ b) : next.blocks.layout k = s.blocks.layout k := by
    simp [Sparse.Blocks.layout, next, cell_lookup_other h]
  have oldTree {k : Block} {tree : Sparse.Tree} (hk : next.blocks k = some tree) (ne : k ≠ b) :
      s.blocks k = some tree := by
    rwa [cell_lookup_other (v := value) ne] at hk
  have newTree {k : Block} {tree : Sparse.Tree} (hk : next.blocks k = some tree) (eq : k = b) :
      tree = [root s.nextTag] := by
    subst k
    exact Option.some.inj (hk.symm.trans here)
  have old_tag_bound {k : Block} {infos : List Sparse.ItemInfo} {info : Sparse.ItemInfo}
      (ne : k ≠ b) (hk : next.blocks.layout k = some infos) (mem : info ∈ infos) :
      info.tag < s.nextTag :=
    ((wf.metadata.treeValid _ _ ((layoutOther ne).symm.trans hk)).2.2.2 info mem).1
  have info_here {infos : List Sparse.ItemInfo} {info : Sparse.ItemInfo}
      (lookup : next.blocks.layout b = some infos) (member : info ∈ infos) :
      info.tag = s.nextTag := by
    have eq := Option.some.inj (layoutHere.symm.trans lookup)
    subst infos
    rw [List.mem_singleton.mp member]
    rfl
  have metadata : Sparse.MetadataValid next.blocks.layout next.heap next.calls next.nextTag next.nextCall := by
    refine { wf.metadata with
      blocksFinite := ?_, heapFinite := ?_, treeValid := ?_, tagsUnique := ?_, sameBlocks := ?_ }
    · obtain ⟨keys, covers⟩ := wf.metadata.blocksFinite
      refine ⟨b :: keys, ?_⟩
      intro k present
      by_cases h : k = b
      · exact List.mem_cons.mpr (Or.inl h)
      · rw [layoutOther h] at present
        exact List.mem_cons.mpr (Or.inr (covers k present))
    · obtain ⟨keys, covers⟩ := wf.metadata.heapFinite
      refine ⟨(b, 0) :: keys, ?_⟩
      intro l present
      by_cases h : l = (b, 0)
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (covers l (by simpa [next, withCell, h] using present)))
    · intro k infos lookup
      by_cases h : k = b
      · subst k
        have eq := Option.some.inj (layoutHere.symm.trans lookup)
        subst infos
        refine ⟨fresh_positive fresh, by simp, ⟨(root s.nextTag).info, by simp, rfl, rfl, rfl, ?_⟩, ?_⟩
        · intro info mem
          exact Or.inl (List.mem_singleton.mp mem)
        · intro info mem
          rw [List.mem_singleton.mp mem]
          refine ⟨Nat.lt_succ_self _, ?_, ?_⟩
          · simp [root]
          · intro parents parent rest impossible
            simp [root] at impossible
      · obtain ⟨pos, nd, rootSpec, items⟩ := wf.metadata.treeValid _ _ ((layoutOther h).symm.trans lookup)
        exact ⟨pos, nd, rootSpec, fun item mem =>
          let old := items item mem
          ⟨Nat.lt_succ_of_lt old.1, old.2⟩⟩
    · intro k j xs ys i a kmap jmap ki ja tags
      by_cases kNew : k = b <;> by_cases jNew : j = b
      · exact kNew.trans jNew.symm
      · subst k
        rw [info_here kmap ki] at tags
        exact (Nat.ne_of_lt (old_tag_bound jNew jmap ja) tags.symm).elim
      · subst j
        rw [info_here jmap ja] at tags
        exact (Nat.ne_of_lt (old_tag_bound kNew kmap ki) tags).elim
      · exact wf.metadata.tagsUnique _ _ _ _ _ _ ((layoutOther kNew).symm.trans kmap)
          ((layoutOther jNew).symm.trans jmap) ki ja tags
    · intro k
      by_cases h : k = b
      · subst k
        exact ⟨fun _ => ⟨0, by simp [next, withCell]⟩, fun _ => by simp [layoutHere]⟩
      · rw [layoutOther h, wf.metadata.sameBlocks]
        exact exists_congr (fun off => by rw [cell_heap_other (s := s) (v := value) h])
  change Source.StateWF next
  refine {
    metadata := metadata
    items := ?_
    roots := ?_
    moreInit := ?_
    moreActive := ?_
    protectedParents := ?_
    noActiveCousins := ?_ }
  · intro k tree lookup item mem
    by_cases h : k = b
    · rw [newTree lookup h] at mem
      rw [List.mem_singleton.mp mem]
      exact root_valid _
    · exact wf.items _ _ (oldTree lookup h) item mem
  · intro k tree lookup item mem isRoot off
    by_cases h : k = b
    · subst k
      rw [newTree lookup rfl] at mem
      rw [List.mem_singleton.mp mem]
      by_cases atZero : off = 0
      · simp [root, atZero, next, withCell]
      · have neq : (b, off) ≠ ((b, 0) : Location) := fun e => atZero (congrArg Prod.snd e)
        simp [root, atZero, next, withCell, neq, fresh_absent fresh off]
    · have prior := wf.roots _ _ (oldTree lookup h) item mem isRoot off
      have valueEq : next.heap (k, off) = s.heap (k, off) := cell_heap_other h
      rw [← valueEq] at prior
      exact prior
  · intro k tree lookup a ma c mc parent off init
    by_cases h : k = b
    · rw [newTree lookup h] at ma mc
      rwa [List.mem_singleton.mp ma, ← List.mem_singleton.mp mc]
    · exact wf.moreInit _ _ (oldTree lookup h) a ma c mc parent off init
  · intro k tree lookup a ma c mc parent off active
    by_cases h : k = b
    · rw [newTree lookup h] at ma mc
      rwa [List.mem_singleton.mp ma, ← List.mem_singleton.mp mc]
    · exact wf.moreActive _ _ (oldTree lookup h) a ma c mc parent off active
  · intro k tree lookup a ma c mc parent off init prot
    by_cases h : k = b
    · rw [newTree lookup h] at mc
      simp [List.mem_singleton.mp mc, root, protectorActive] at prot
    · exact wf.protectedParents _ _ (oldTree lookup h) a ma c mc parent off init prot
  · intro k tree lookup a ma c mc cousin off init active
    by_cases h : k = b
    · rw [newTree lookup h] at ma mc
      simp [List.mem_singleton.mp ma, List.mem_singleton.mp mc, accessRelation] at cousin
    · exact wf.noActiveCousins _ _ (oldTree lookup h) a ma c mc cousin off init active


private theorem cells_related {scalarRel : OpenCall.ScalarRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {b : Block}
    (related : StateRel scalarRel view owners t s) (value : Sparse.Scalar) :
    StateRel scalarRel (localView view (b, 0)) owners (withCell t b value) (withCell s b value) := by
  refine ⟨?_, ?_, congrArg (· + 1) related.nextTag, related.nextCall, related.calls, ?_,
    related.live, related.uniqueOwner⟩
  · intro loc
    by_cases same : loc = (b, 0) <;> simp [withCell, same, related.heapDomain]
  · intro k
    by_cases same : k = b
    · subst k
      rw [cell_at, cell_at, related.nextTag]
      intro off
      refine ⟨rfl, ?_⟩
      intro a ma c mc _
      rw [List.map_singleton, List.mem_singleton] at ma mc
      subst a c
      exact ⟨rfl, .refl _⟩
    · rw [cell_lookup_other same, cell_lookup_other same]
      exact related.blocks k
  · intro loc present
    by_cases same : loc = (b, 0)
    · exact Or.inr (Or.inl (Or.inl same))
    · have old : (t.heap loc).isSome = true := by simpa [withCell, same] using present
      rcases related.heap loc old with publicByte | localProof | uniqueProof
      · exact Or.inl (by simpa [PublicAt, withCell, same] using publicByte)
      · exact Or.inr (Or.inl (Or.inr localProof))
      · exact Or.inr (Or.inr uniqueProof)

private theorem allocated_local {s : Sparse.State} {b : Block}
    (fresh : FreshBlock s.heap b) (v : Sparse.Scalar) :
    LocalCell (withCell s b v) (b, 0) s.nextTag := by
  refine ⟨?_, ⟨root s.nextTag, cell_at s b v, rfl, rfl, ?_⟩⟩
  · intro off
    by_cases h : off = 0
    · simp [withCell, h]
    · have ne : (b, off) ≠ ((b, 0) : Location) := fun e => h (congrArg Prod.snd e)
      simp [withCell, ne, h, fresh_absent fresh off]
  · simp [Sparse.Item.effective, root]

private theorem preserve_root {s : Sparse.State} {referent : Location} {old : Sparse.NumericTag}
    {b : Block} (incoming : RootReferent s referent old) (different : referent.1 ≠ b)
    (v : Sparse.Scalar) : RootReferent (withCell s b v) referent old := by
  refine ⟨?_, ?_⟩
  · rw [cell_heap_other different]
    exact incoming.allocated
  · obtain ⟨item, lookup, tag⟩ := incoming.root
    exact ⟨item, (cell_lookup_other different).trans lookup, tag⟩

private theorem preserve_fresh_call {s : Sparse.State} {owners : CallMap} {call : CallId}
    {b : Block} (fresh : FreshEntryCall owners s call) (v : Sparse.Scalar) :
    FreshEntryCall owners (withCell s b v) call := by
  refine ⟨fresh.empty, ?_⟩
  intro k tree lookup item mem
  by_cases atNew : k = b
  · subst k
    rw [cell_at] at lookup
    have eq := Option.some.inj lookup
    subst tree
    rw [List.mem_singleton.mp mem]
    simp [root]
  · exact fresh.fresh k tree (((cell_lookup_other atNew).symm).trans lookup) item mem

private theorem initialized_write {program : OpenCall.Program} {s : Sparse.State} {b : Block}
    (value : Sparse.Scalar) :
    Head program (.write (.place (cell s b)) (.val [value])) (withCell s b .poison)
      (.val [.poison]) (withCell s b value) [] := by
  let item := root s.nextTag
  have access : ProtectedWrite.writeAt s.calls item.info.path item 0 = some ⟨.initialized, .active⟩ := by
    simp [item, root, ProtectedWrite.writeAt, accessRelation, protectorActive, Sparse.Item.effective,
      applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  have writeItem : ProtectedWrite.writeItem s.calls item.info.path [0] item = some item := by
    have entries : (fun off => if off = 0 then ProtectedWrite.writeAt s.calls item.info.path item off
        else item.entries off) = item.entries := by
      funext off
      by_cases h : off = 0
      · subst off
        exact access
      · simp [h]
    simp [ProtectedWrite.writeItem, access, entries]
  have run : ProtectedWrite.write [item] s.calls (cell s b) = some [item] := by
    have tag : item.info.tag = s.nextTag := rfl
    simp [ProtectedWrite.write, cell, tag, Sparse.Place.offsets, List.range_succ, List.mapM_cons, writeItem]
  have hs : (withCell s b .poison).heap (cell s b).location = some .poison := by
    simp [withCell, cell]
  have writeHead := OpenCall.Head.write (program := program) (value := value)
    rfl hs (cell_at s b .poison) run
  have heapEq : (OpenCall.overwrite (withCell s b .poison) (cell s b).location value).heap =
      (withCell s b value).heap := by
    funext l
    by_cases h : l = (b, 0) <;> simp [OpenCall.overwrite, withCell, cell, h]
  have blocksEq : replaceBlock (withCell s b .poison).blocks b [item] = (withCell s b value).blocks := by
    funext k
    by_cases h : k = b <;> simp [withCell, replaceBlock, h, item]
  change OpenCall.Head program (.write (.place (cell s b)) (.val [value])) (withCell s b .poison)
    (.val [.poison])
    ⟨(OpenCall.overwrite (withCell s b .poison) (cell s b).location value).heap,
      replaceBlock (withCell s b .poison).blocks b [item], s.calls, s.nextTag + 1, s.nextCall⟩ [] at writeHead
  rw [heapEq, blocksEq] at writeHead
  exact .entry (.openCall writeHead)

private def initializedBody (p : Sparse.Place) (value : Sparse.Scalar) : Source.Expr :=
  OpenCall.seq (.write (.place p) (.val [value])) (.place p)

private theorem substitute_place (p : Sparse.Place) (value : Sparse.Scalar) :
    (OpenCall.seq (.write (.var "x") (.val [value])) (.var "x")).bindResult
      (some "x") (.place p) = initializedBody p value := by
  simp [OpenCall.seq, Expr.bindResult, Expr.subst, Result.toExpr, initializedBody]

private theorem steps_new_place {program : OpenCall.Program} {s : Sparse.State} {b : Block}
    (fresh : FreshBlock s.heap b) (wf : Source.StateWF s) (value : Sparse.Scalar) :
    Source.Steps (Head program) 4 (newPlace value) s (.place (cell s b)) (withCell s b value) := by
  let body := OpenCall.seq (.write (.var "x") (.val [value])) (.var "x")
  let last : Source.Expr := .place (cell s b)
  refine ⟨.letE (some "x") last body, withCell s b .poison, ?_,
    initializedBody (cell s b) value, withCell s b .poison, ?_,
    OpenCall.seq (.val [.poison]) last, withCell s b value, ?_, last, withCell s b value, ?_, rfl, rfl⟩
  · exact ⟨[.letRhs (some "x") body], _, _, rfl, rfl, .alloc fresh (fresh_no_block wf fresh)⟩
  · exact ⟨[], _, _, rfl, (substitute_place _ _).symm, .entry (.copyBind (.bind rfl))⟩
  · exact ⟨[.letRhs none last], _, _, rfl, rfl, initialized_write value⟩
  · exact ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind rfl))⟩

theorem allocate_local_pointer_core {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {referent : Location} {old : Sparse.NumericTag} {call : CallId}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (present : (s.heap referent).isSome = true)
    (publicByte : PublicAt scalarRel t.heap s.heap referent)
    (opened : FreshEntryCall owners s call) (bounds : OwnersBelow owners s.nextTag) :
    ∃ block,
      let p := cell s block
      let value := Sparse.Scalar.pointer referent old
      let t' := withCell t block value
      let s' := withCell s block value
      let privateView := localView view p.location
      FreshBlock s.heap block ∧ FreshBlock t.heap block ∧
      Source.Steps (Head programT) 4 (newPlace value) t (.place p) t' ∧
      Source.Steps (Head programS) 4 (newPlace value) s (.place p) s' ∧
      StateRel scalarRel privateView owners t' s' ∧ Source.StateWF t' ∧ Source.StateWF s' ∧
      PointerCell privateView t' s' p referent old ∧
      PublicAt scalarRel t'.heap s'.heap referent ∧
      FreshEntryCall owners s' call ∧ OwnersBelow owners s'.nextTag := by
  obtain ⟨b, freshS⟩ := fresh_exists wfS.metadata.heapFinite
  have freshT := fresh_transfer related.heapDomain freshS
  have distinct : referent.1 ≠ b := Nat.ne_of_lt (freshS.above referent present)
  let value := Sparse.Scalar.pointer referent old
  have sameCell : cell t b = cell s b := by simp [cell, related.nextTag]
  have targetRun := steps_new_place (program := programT) freshT wfT value
  have sourceRun := steps_new_place (program := programS) freshS wfS value
  rw [sameCell] at targetRun
  refine ⟨b, freshS, freshT, targetRun, sourceRun, cells_related related value,
    state_with_cell_wf wfT freshT value, state_with_cell_wf wfS freshS value, ?_,
    ?_,
    preserve_fresh_call opened value, ?_⟩
  · refine ⟨rfl, ⟨Ne.symm distinct, ?_, allocated_local freshS value⟩,
      Or.inl rfl, ?_, ?_⟩
    · simpa [cell, ← related.nextTag] using allocated_local freshT value
    · simp [withCell, cell]
    · simp [withCell, cell]
  · unfold PublicAt
    rw [cell_heap_other distinct, cell_heap_other distinct]
    exact publicByte
  · intro c payload tag l owned mem
    obtain ⟨n, number, lt⟩ := bounds c payload tag l owned mem
    exact ⟨n, number, Nat.lt_succ_of_lt lt⟩


theorem allocate_local_pointer {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {referent : Location} {old : Sparse.NumericTag} {call : CallId}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t referent old) (rootS : RootReferent s referent old)
    (publicByte : PublicAt scalarRel t.heap s.heap referent)
    (opened : FreshEntryCall owners s call) (bounds : OwnersBelow owners s.nextTag) :
    ∃ block,
      let p := cell s block
      let value := Sparse.Scalar.pointer referent old
      let t' := withCell t block value
      let s' := withCell s block value
      let privateView := localView view p.location
      FreshBlock s.heap block ∧ FreshBlock t.heap block ∧
      Source.Steps (Head programT) 4 (newPlace value) t (.place p) t' ∧
      Source.Steps (Head programS) 4 (newPlace value) s (.place p) s' ∧
      StateRel scalarRel privateView owners t' s' ∧ Source.StateWF t' ∧ Source.StateWF s' ∧
      PointerCell privateView t' s' p referent old ∧
      RootReferent t' referent old ∧ RootReferent s' referent old ∧
      PublicAt scalarRel t'.heap s'.heap referent ∧
      FreshEntryCall owners s' call ∧ OwnersBelow owners s'.nextTag := by
  obtain ⟨b, freshS, freshT, runT, runS, linked, newT, newS, pointer, public', opened', bound'⟩ :=
    allocate_local_pointer_core (programT := programT) (programS := programS)
      related wfT wfS rootS.allocated publicByte opened bounds
  have distinct := Nat.ne_of_lt (freshS.above referent rootS.allocated)
  exact ⟨b, freshS, freshT, runT, runS, linked, newT, newS, pointer,
    preserve_root rootT distinct _, preserve_root rootS distinct _, public', opened', bound'⟩

private theorem lift_entry_step {program : OpenCall.Program} {e e' : Source.Expr} {s s' : Sparse.State}
    (step : Source.PrimStep (Entry.Head program) e s e' s' []) :
    Source.PrimStep (Head program) e s e' s' [] := by
  obtain ⟨frames, redex, reduct, input, output, head⟩ := step
  exact ⟨frames, redex, reduct, input, output, .entry head⟩

private theorem lift_entry_run {program : OpenCall.Program} {n : Nat} {e last : Source.Expr}
    {s s' : Sparse.State} (run : Source.Steps (Entry.Head program) n e s last s') :
    Source.Steps (Head program) n e s last s' := by
  induction n generalizing e s with
  | zero => exact run
  | succ n ih =>
    obtain ⟨e', mid, step, tail⟩ := run
    exact ⟨e', mid, lift_entry_step step, ih tail⟩

private theorem lift_let_prim {program : OpenCall.Program} {binder : Option String}
    {e e' body : Source.Expr} {s s' : Sparse.State} (step : Source.PrimStep (Head program) e s e' s' []) :
    Source.PrimStep (Head program) (.letE binder e body) s (.letE binder e' body) s' [] := by
  obtain ⟨frames, redex, reduct, input, output, head⟩ := step
  have fillAppend (r : Source.Expr) :
      Source.fill (frames ++ [.letRhs binder body]) r = .letE binder (Source.fill frames r) body := by
    simp [Source.fill, List.foldl_append, Source.Frame.fill]
  exact ⟨frames ++ [.letRhs binder body], redex, reduct,
    by rw [input, fillAppend], by rw [output, fillAppend], head⟩

private theorem lift_let_steps {program : OpenCall.Program} {binder : Option String} {n : Nat}
    {e last body : Source.Expr} {s s' : Sparse.State}
    (steps : Source.Steps (Head program) n e s last s') :
    Source.Steps (Head program) n (.letE binder e body) s (.letE binder last body) s' := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := steps
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨e', mid, step, rest⟩ := steps
    exact ⟨.letE binder e' body, mid, lift_let_prim step, ih rest⟩

private theorem append_steps {program : OpenCall.Program} {m n : Nat}
    {e mid last : Source.Expr} {s next final : Sparse.State}
    (first : Source.Steps (Head program) n e s mid next)
    (rest : Source.Steps (Head program) m mid next last final) :
    Source.Steps (Head program) (m + n) e s last final := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := first
    exact rest
  | succ n ih =>
    obtain ⟨e', state, step, tail⟩ := first
    exact ⟨e', state, step, ih tail⟩

private theorem bind_primitive {program : OpenCall.Program} {binder : Option String} {r : Source.Result}
    {rhs body after : Source.Expr} {s : Sparse.State}
    (toResult : rhs.toResult = some r) (output : body.bindResult binder r = after) :
    Source.PrimStep (Head program) (.letE binder rhs body) s after s [] :=
  ⟨[], _, _, rfl, output.symm, .entry (.copyBind (.bind toResult))⟩

private theorem bind_call_id (c : CallId) (v : Sparse.Scalar) (f g : Source.Result) (side : Bool) :
    (callBody (.var "c") v f g side).bindResult (some "c") (.val [.callId c]) =
      callBody (.val [.callId c]) v f g side := by
  cases f <;> cases g <;> cases side <;>
    simp [callBody, localBody, newPlace, retagPlace, callsWith, OpenCall.seq, OpenCall.callExpr,
      Expr.bindResult, Expr.subst, Result.toExpr]

private theorem bind_outer_place (p : Sparse.Place) (c : CallId) (f g : Source.Result) (side : Bool) :
    (localBody (.var "x") (.val [.callId c]) f g side).bindResult (some "x") (.place p) =
      localBody (.place p) (.val [.callId c]) f g side := by
  cases f <;> cases g <;> cases side <;>
    simp [localBody, retagPlace, callsWith, OpenCall.seq, OpenCall.callExpr,
      Expr.bindResult, Expr.subst, Result.toExpr]

private theorem normalized_retag {program : OpenCall.Program} {s : Sparse.State} (p : Sparse.Place) (c : CallId) (f g : Source.Result) (side : Bool) :
    Source.PrimStep (Head program) (localBody (.place p) (.val [.callId c]) f g side)
      s (Entry.retagThen p c (Entry.beforeF p c f g side)) s [] := by
  have callsEq : callsWith (.place p) (.val [.callId c]) f g side = Entry.beforeF p c f g side := by
    cases side <;> rfl
  have sub : (.write (.var "p") (.retag (.copy (.var "p")) (.val [.callId c]) .mutable false 1 .fnEntry)
      : Source.Expr).bindResult (some "p") (.place p) =
      .write (.place p) (.retag (.copy (.place p)) (.val [.callId c]) .mutable false 1 .fnEntry) := by
    simp [Expr.bindResult, Expr.subst, Result.toExpr]
  unfold localBody retagPlace Entry.retagThen OpenCall.seq
  rw [callsEq]
  exact lift_let_prim (bind_primitive rfl sub)

private theorem entry_steps {program : OpenCall.Program} {s opened allocated last : Sparse.State}
    {p : Sparse.Place} {c : CallId} {value : Sparse.Scalar} {f g : Source.Result} {side : Bool}
    (init : Source.PrimStep (Head program) .initCall s (.val [.callId c]) opened [])
    (alloc : Source.Steps (Head program) 4 (newPlace value) opened (.place p) allocated)
    (retag : Source.Steps (Head program) 4
      (Entry.retagThen p c (Entry.beforeF p c f g side)) allocated (Entry.beforeF p c f g side) last) :
    Source.Steps (Head program) 12 (entryExpr value f g side) s (Entry.beforeF p c f g side) last := by
  let localExpr := localBody (.var "x") (.val [.callId c]) f g side
  have tail : Source.Steps (Head program) 6 (.letE (some "x") (.place p) localExpr)
      allocated (Entry.beforeF p c f g side) last :=
    ⟨localBody (.place p) (.val [.callId c]) f g side, allocated,
      bind_primitive rfl (bind_outer_place p c f g side),
      Entry.retagThen p c (Entry.beforeF p c f g side), allocated, normalized_retag p c f g side, retag⟩
  have localRun : Source.Steps (Head program) 10 (callBody (.val [.callId c]) value f g side)
      opened (Entry.beforeF p c f g side) last :=
    append_steps (lift_let_steps alloc) tail
  exact ⟨.letE (some "c") (.val [.callId c]) (callBody (.var "c") value f g side), opened,
    lift_let_prim init, callBody (.val [.callId c]) value f g side, opened,
    bind_primitive rfl (bind_call_id c value f g side), localRun⟩

private theorem outside_allocation {s after : Sparse.State} {b referent : Block} {val : Sparse.Scalar}
    (frame : Entry.Outside referent b (withCell s b val) after) :
    Entry.Outside referent b s after := by
  refine ⟨frame.calls, ?_, ?_⟩
  · intro k hr hb
    rw [frame.blocks k hr hb]
    simp [withCell, replaceBlock, hb]
  · intro l hr hb
    rw [frame.heap l hr hb]
    have diff : l ≠ (b, 0) := fun eq => hb (congrArg Prod.fst eq)
    simp [withCell, diff]

theorem init_allocate_retag {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {referent : Location} {old : Sparse.NumericTag}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t referent old) (rootS : RootReferent s referent old)
    (publicByte : PublicAt scalarRel t.heap s.heap referent) (bounds : OwnersBelow owners s.nextTag)
    (argFT argFS argGT argGS : Source.Result) :
    ∃ block t' s',
      let c := s.nextCall
      let p := cell s block
      let value := Sparse.Scalar.pointer referent old
      let tag := [old, s.nextTag + 1]
      let owner := Entry.ownCall (Entry.ownCall owners c []) c [(tag, referent)]
      let privateView := localView view p.location
      let tCall := Entry.initCall t
      let sCall := Entry.initCall s
      Source.Steps (Head programT) 12 (entryExpr value argFT argGT true)
        t (Entry.beforeF p c argFT argGT true) t' ∧
      Source.Steps (Head programS) 12 (entryExpr value argFS argGS false)
        s (Entry.beforeF p c argFS argGS false) s' ∧
      OpenCall.FramedState scalarRel privateView owner c tag p.location referent (.reserved false) t' s' ∧
      Source.StateWF t' ∧ LocalCleanup t' s' referent p.location p.tag ∧
      OwnersBelow owner s'.nextTag ∧ PublicAt scalarRel t'.heap s'.heap referent ∧
      Activation.Site p referent old (s.nextTag + 1) c t' s' ∧
      FreshBlock s.heap block ∧
      Entry.Outside referent.1 block tCall t' ∧ Entry.Outside referent.1 block sCall s' := by
  obtain ⟨openT, openS, wfT', wfS', linked, opened, bound⟩ :=
    Entry.start_entry_call (programT := programT) (programS := programS) related wfT wfS bounds
  obtain ⟨b, freshS, _, allocT, allocS, afterAlloc, wfAllocT, wfAllocS, pointer, referentT, referentS,
      publicAlloc, openedAlloc, boundAlloc⟩ :=
    allocate_local_pointer (programT := programT) (programS := programS)
      linked wfT' wfS' ⟨rootT.allocated, rootT.root⟩ ⟨rootS.allocated, rootS.root⟩ publicByte opened bound
  obtain ⟨tag, t', s', tagEq, retagT, retagS, framed, wfFinalT, cleanup, boundFinal, publicFinal, site, frameT, frameS⟩ :=
    Entry.retag_setup_reserved (programT := programT) (programS := programS)
      afterAlloc wfAllocT wfAllocS referentT referentS openedAlloc boundAlloc pointer publicAlloc
      argFT argFS argGT argGS
  subst tag
  exact ⟨b, t', s', entry_steps (lift_entry_step openT) allocT (lift_entry_run retagT),
    entry_steps (lift_entry_step openS) allocS (lift_entry_run retagS),
    framed, wfFinalT, cleanup, boundFinal, publicFinal, site, freshS,
    outside_allocation frameT, outside_allocation frameS⟩

theorem keep_root_aliases {s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {b : Block} {v : Sparse.Scalar} (root : Entry.RootWithAliases s loc old) (different : loc.1 ≠ b) :
    Entry.RootWithAliases (withCell s b v) loc old := by
  obtain ⟨item, aliases, tree, tag, ancestry, stable⟩ := root.tree
  exact ⟨(congrArg Option.isSome (cell_heap_other different)).trans root.allocated,
    item, aliases, (cell_lookup_other different).trans tree, tag, ancestry, stable⟩

private theorem replay_before_allocation {s after : Sparse.State} {loc : Location}
    {b : Block} {v : Sparse.Scalar} {old via : Sparse.NumericTag} {call : CallId}
    (different : loc.1 ≠ b)
    (replay : Entry.RetagReplay (withCell (Entry.initCall s) b v) after loc old via call) :
    Entry.RetagReplay s after loc old via call := by
  obtain ⟨r, aliases, oldTree, tag, ancestry, newTree⟩ := replay.ordered
  refine ⟨⟨r, aliases, ?_, tag, ancestry, newTree⟩, ?_⟩
  · rw [cell_lookup_other different] at oldTree
    exact oldTree
  · exact replay.heapAt.trans (cell_heap_other different)

theorem init_allocate_retag_with_aliases {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {referent : Location} {old : Sparse.NumericTag}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : Entry.RootWithAliases t referent old) (rootS : Entry.RootWithAliases s referent old)
    (publicByte : PublicAt scalarRel t.heap s.heap referent) (bounds : OwnersBelow owners s.nextTag)
    (argFT argFS argGT argGS : Source.Result) :
    ∃ block t' s',
      let c := s.nextCall
      let p := cell s block
      let value := Sparse.Scalar.pointer referent old
      let tag := [old, s.nextTag + 1]
      let owner := Entry.ownCall (Entry.ownCall owners c []) c [(tag, referent)]
      let privateView := localView view p.location
      let tCall := Entry.initCall t
      let sCall := Entry.initCall s
      Source.Steps (Head programT) 12 (entryExpr value argFT argGT true)
        t (Entry.beforeF p c argFT argGT true) t' ∧
      Source.Steps (Head programS) 12 (entryExpr value argFS argGS false)
        s (Entry.beforeF p c argFS argGS false) s' ∧
      OpenCall.FramedState scalarRel privateView owner c tag p.location referent (.reserved false) t' s' ∧
      Source.StateWF t' ∧ LocalCleanup t' s' referent p.location p.tag ∧
      OwnersBelow owner s'.nextTag ∧ PublicAt scalarRel t'.heap s'.heap referent ∧
      Entry.RetagReplay t t' referent old (s.nextTag + 1) c ∧
      Entry.RetagReplay s s' referent old (s.nextTag + 1) c ∧
      Activation.CousinAllocation t' referent old (s.nextTag + 1) c ∧
      Activation.CousinAllocation s' referent old (s.nextTag + 1) c ∧
      FreshBlock s.heap block ∧
      Entry.Outside referent.1 block tCall t' ∧ Entry.Outside referent.1 block sCall s' := by
  obtain ⟨openT, openS, wfT', wfS', linked, opened, bound⟩ :=
    Entry.start_entry_call (programT := programT) (programS := programS) related wfT wfS bounds
  obtain ⟨b, freshS, _, allocT, allocS, afterAlloc, wfAllocT, wfAllocS, pointer,
      publicAlloc, openedAlloc, boundAlloc⟩ :=
    allocate_local_pointer_core (programT := programT) (programS := programS)
      linked wfT' wfS' (referent := referent) (old := old) rootS.allocated publicByte opened bound
  have different := Nat.ne_of_lt (freshS.above referent rootS.allocated)
  obtain ⟨tag, t', s', tagEq, retagT, retagS, framed, wfFinalT, cleanup, boundFinal,
      publicFinal, replayT, replayS, frameT, frameS⟩ :=
    Entry.retag_setup_reserved_with_aliases (programT := programT) (programS := programS)
      afterAlloc wfAllocT wfAllocS (keep_root_aliases ⟨rootT.allocated, rootT.tree⟩ different)
      (keep_root_aliases ⟨rootS.allocated, rootS.tree⟩ different)
      openedAlloc boundAlloc pointer publicAlloc argFT argFS argGT argGS
  subst tag
  have shapeT := Entry.retag_replay_cousins wfAllocT afterAlloc.nextTag.symm replayT
  have shapeS := Entry.retag_replay_cousins wfAllocS rfl replayS
  exact ⟨b, t', s', entry_steps (lift_entry_step openT) allocT (lift_entry_run retagT),
    entry_steps (lift_entry_step openS) allocS (lift_entry_run retagS), framed, wfFinalT, cleanup,
    boundFinal, publicFinal, replay_before_allocation different replayT,
    replay_before_allocation different replayS, shapeT, shapeS, freshS,
    outside_allocation frameT, outside_allocation frameS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation
