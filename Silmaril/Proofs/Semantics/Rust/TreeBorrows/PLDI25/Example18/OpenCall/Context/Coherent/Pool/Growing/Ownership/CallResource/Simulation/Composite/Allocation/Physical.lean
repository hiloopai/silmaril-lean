module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.Entry.Allocation (FreshBlock withCell cell root cell_heap_other cell_lookup_other)
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap
open ProtectorEnd (BlocksEqual BlockEqual)

attribute [local instance] lexOrd

/-- Invert the actual one-scalar allocation head, including its block vacancy check. -/
theorem alloc_effect {program : OpenCall.Program} {st next : Sparse.State} {out : Source.Expr}
    (actual : Entry.Allocation.Head program (.alloc 1) st out next []) :
    ∃ b, FreshBlock st.heap b ∧ st.blocks b = none ∧
      out = .place (cell st b) ∧ next = withCell st b .poison := by
  cases actual with
  | alloc fresh vacant => exact ⟨_, fresh, vacant, rfl, rfl⟩
  | entry edge =>
    cases edge with
    | copyBind step => cases step
    | openCall step => cases step with
      | pure pureStep => cases pureStep

theorem cell_domains {t s : Sparse.State} {b : Block} {vt vs : Sparse.Scalar}
    (domain : ∀ loc, (s.heap loc).isSome = (t.heap loc).isSome) :
    ∀ loc, ((withCell s b vs).heap loc).isSome = ((withCell t b vt).heap loc).isSome := by
  intro loc
  by_cases here : loc = (b, 0) <;> simp [withCell, here, domain loc]

/-- The new byte is the only occupied location of the selected fresh block. -/
theorem cell_present {st : Sparse.State} {b : Block} {v : Sparse.Scalar} {loc : Location}
    (fresh : FreshBlock st.heap b) (onBlock : loc.1 = b)
    (present : ((withCell st b v).heap loc).isSome = true) :
    loc = (b, 0) := by
  by_cases same : loc = (b, 0)
  · exact same
  · obtain ⟨block, off⟩ := loc
    change block = b at onBlock
    subst block
    simp [withCell, same, Entry.Allocation.fresh_absent fresh off] at present

private theorem old_block {st : Sparse.State} {b : Block} {loc : Location} {tree : Sparse.Tree}
    (vacant : st.blocks b = none) (found : st.blocks loc.1 = some tree) : loc.1 ≠ b := by
  intro eq
  rw [eq, vacant] at found
  cases found

theorem source_vacant {t s : Sparse.State} {b : Block}
    (related : BlocksEqual s.calls s.blocks t.blocks) (vacant : t.blocks b = none) :
    s.blocks b = none := by
  have matched := related b
  rw [vacant] at matched
  cases source : s.blocks b <;> simp [source, BlockEqual] at matched ⊢

theorem calls_after_alloc {table : CallResource.Table} {st : Sparse.State} {b : Block} {value : Sparse.Scalar}
    (vacant : st.blocks b = none) (held : CallResource.Interprets table st) :
    CallResource.Interprets table (withCell st b value) := by
  refine ⟨held.live, fun h j => Nat.lt_succ_of_lt (held.fresh h j), ?_, held.unique⟩
  intro c payload tag locations loc kind callAt tagAt locAt
  obtain ⟨same, live, issued, tree, node, blockAt, writerAt, protector, enabled⟩ :=
    held.entries callAt tagAt locAt
  exact ⟨same, live, Nat.lt_succ_of_lt issued, tree, node,
    (cell_lookup_other (old_block vacant blockAt)).trans blockAt, writerAt, protector, enabled⟩

private theorem layout_other {st : Sparse.State} {b : Block} {loc : Location}
    {value : Sparse.Scalar} {tag : Sparse.NumericTag} (away : loc.1 ≠ b) :
    (withCell st b value).blocks.layout.path loc.1 tag = st.blocks.layout.path loc.1 tag := by
  simp [Sparse.Layout.path, Sparse.Blocks.layout, cell_lookup_other away]

/-- All call entries still point into pre-existing allocations and retain their paths. -/
theorem call_projection_after_alloc {table : CallResource.Table} {st : Sparse.State} {b : Block}
    {value : Sparse.Scalar} (vacant : st.blocks b = none) (held : CallResource.Interprets table st) :
    callProjection (withCell st b value).blocks.layout table = callProjection st.blocks.layout table := by
  funext c
  unfold callProjection
  cases atCall : get? table c with
  | none => rfl
  | some payload =>
    simp only [Option.map_some]
    congr 1
    unfold List.flatMap
    apply congrArg List.flatten
    apply List.map_congr_left
    intro entry member
    rcases entry with ⟨tag, locations⟩
    apply List.map_congr_left
    intro addressed found
    obtain ⟨loc, kind⟩ := addressed
    obtain ⟨_, access⟩ := held.entries atCall (LawfulFiniteMap.toList_get.mp member)
      (LawfulFiniteMap.toList_get.mp found)
    obtain ⟨tree, _, blockAt, _⟩ := access.item
    change ((withCell st b value).blocks.layout.path loc.1 tag, loc) =
      (st.blocks.layout.path loc.1 tag, loc)
    rw [layout_other (old_block vacant blockAt)]

private theorem control_after_alloc {st : Sparse.State} {b : Block} {loc : Location}
    {tag : Sparse.NumericTag} {value stored : Sparse.Scalar} {kind : TagView.Kind}
    (issued : tag < st.nextTag) (vacant : st.blocks b = none)
    (old : TagView.Mixed.Control kind st loc tag value) :
    TagView.Mixed.Control kind (withCell st b stored) loc tag value := by
  cases kind with
  | publicTag =>
    intro tree blockAt item member tagAt live
    by_cases fresh : loc.1 = b
    · have rootAt : tree = [root st.nextTag] := by
        simpa [withCell, replaceBlock, fresh] using blockAt.symm
      subst tree
      rw [List.mem_singleton.mp member] at tagAt
      exact (Nat.ne_of_gt issued tagAt).elim
    · have before : st.blocks loc.1 = some tree := (cell_lookup_other fresh).symm.trans blockAt
      obtain ⟨owned, byte⟩ := old tree before item member tagAt live
      exact ⟨owned, (cell_heap_other fresh).trans byte⟩
  | localTag =>
    obtain ⟨byte, item, blockAt, tagAt, unprotected, perm⟩ := old
    have away := old_block vacant blockAt
    exact ⟨(cell_heap_other away).trans byte, item, (cell_lookup_other away).trans blockAt,
      tagAt, unprotected, perm⟩
  | reserved | active =>
    obtain ⟨byte, tree, writer, blockAt, writerAt, live, shape⟩ := old
    have away := old_block vacant blockAt
    exact ⟨(cell_heap_other away).trans byte, tree, writer, (cell_lookup_other away).trans blockAt,
      writerAt, live, shape⟩

private theorem view_kind {tags : TagView.Table} {m : HeapView.Map} {st : Sparse.State}
    {tag : Sparse.NumericTag} {loc : Location} {value : Sparse.Scalar}
    (old : TagView.Mixed.Projects tags m st) (view : TagView.viewByte m tag loc = some value) :
    ∃ kind, get? tags tag = some kind := by
  unfold TagView.viewByte at view
  cases found : get? m (tag, loc.1) with
  | none => simp [found] at view
  | some bytes =>
    obtain ⟨kind, atTag, _⟩ := old.kind found
    exact ⟨kind, atTag⟩

private theorem projects_after_alloc {tags : TagView.Table} {m : HeapView.Map} {st : Sparse.State}
    {b : Block} {value : Sparse.Scalar}
    (vacant : st.blocks b = none) (old : TagView.Mixed.Projects tags m st)
    (fresh : ∀ {tag kind}, get? tags tag = some kind → tag < st.nextTag) :
    TagView.Mixed.Projects (Iris.Std.insert tags st.nextTag .publicTag) m (withCell st b value) := by
  constructor
  · intro tag block bytes found
    obtain ⟨kind, tagAt, concrete⟩ := old.kind found
    have apart := (Nat.ne_of_lt (fresh tagAt)).symm
    exact ⟨kind, by rw [Iris.Std.get?_insert_ne apart]; exact tagAt, concrete⟩
  · exact old.oneBlock
  · intro tag loc stored kind found represented
    obtain ⟨previous, atTag⟩ := view_kind old represented
    have issued := fresh atTag
    rw [Iris.Std.get?_insert_ne (Nat.ne_of_lt issued).symm] at found
    exact control_after_alloc issued vacant (old.control found represented)

theorem views_after_alloc {tags : TagView.Table} {mt ms : HeapView.Map} {t s : Sparse.State}
    {b : Block} {vt vs : Sparse.Scalar}
    (targetVacant : t.blocks b = none) (sourceVacant : s.blocks b = none)
    (counter : s.nextTag = t.nextTag) (old : TagView.Mixed.Interpretation tags mt ms t s) :
    TagView.Mixed.Interpretation (Iris.Std.insert tags s.nextTag .publicTag) mt ms
      (withCell t b vt) (withCell s b vs) := by
  refine ⟨?_, ?_, projects_after_alloc sourceVacant old.source (fun found => (old.fresh found).2),
    old.domains⟩
  · intro tag kind found
    by_cases same : s.nextTag = tag
    · subst tag
      exact ⟨by rw [counter]; exact Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · rw [Iris.Std.get?_insert_ne same] at found
      obtain ⟨ltT, ltS⟩ := old.fresh found
      exact ⟨Nat.lt_succ_of_lt ltT, Nat.lt_succ_of_lt ltS⟩
  · rw [counter]
    exact projects_after_alloc targetVacant old.target (fun found => (old.fresh found).1)

theorem private_after_alloc {tags : TagView.Table} {mt : HeapView.Map} {table : CallResource.Table}
    {st : Sparse.State} {b : Block} {value : Sparse.Scalar} {loc : Location}
    (away : loc.1 ≠ b) (vacant : st.blocks b = none)
    (calls : CallResource.Interprets table st)
    (fresh : ∀ {tag kind}, get? tags tag = some kind → tag < st.nextTag)
    (old : (heapletProjection st.blocks.layout tags mt).privateAt
      (callProjection st.blocks.layout table) loc) :
    (heapletProjection (withCell st b value).blocks.layout (Iris.Std.insert tags st.nextTag .publicTag) mt).privateAt
      (callProjection (withCell st b value).blocks.layout table) loc := by
  rw [call_projection_after_alloc vacant calls]
  rcases old with ⟨tag, kindAt, viewAt⟩ | ⟨c, path, payload, ⟨tag, pathAt, kindAt, viewAt⟩, callAt, member⟩
  · exact .inl ⟨tag, by rwa [Iris.Std.get?_insert_ne (Nat.ne_of_lt (fresh kindAt)).symm], viewAt⟩
  · refine .inr ⟨c, path, payload, ⟨tag, ?_, ?_, viewAt⟩, callAt, member⟩
    · exact (layout_other away).trans pathAt
    · rwa [Iris.Std.get?_insert_ne (Nat.ne_of_lt (fresh kindAt)).symm]

private theorem blocks_after_alloc {t s : Sparse.State} {b : Block} {vt vs : Sparse.Scalar}
    (counter : s.nextTag = t.nextTag) (old : BlocksEqual s.calls s.blocks t.blocks) :
    BlocksEqual (withCell s b vs).calls (withCell s b vs).blocks (withCell t b vt).blocks := by
  intro k
  by_cases here : k = b
  · subst k
    simp only [withCell, replaceBlock, ite_true, BlockEqual, ← counter]
    intro offset
    refine ⟨rfl, ?_⟩
    intro left inLeft right inRight _
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at inLeft inRight
    subst left right
    exact ⟨rfl, .refl _⟩
  · rw [cell_lookup_other here, cell_lookup_other here]
    exact old k

theorem state_after_alloc {scalar : OpenCall.ScalarRel} {table : CallResource.Table}
    {tags : TagView.Table} {mt : HeapView.Map} {t s : Sparse.State} {b : Block} {vt vs : Sparse.Scalar}
    (sourceVacant : s.blocks b = none) (targetFresh : FreshBlock t.heap b)
    (calls : CallResource.Interprets table s)
    (fresh : ∀ {tag kind}, get? tags tag = some kind → tag < s.nextTag)
    (old : StateRel scalar (heapletProjection s.blocks.layout tags mt)
      (callProjection s.blocks.layout table) t s) (relatedValue : scalar vt vs) :
    StateRel scalar
      (heapletProjection (withCell s b vs).blocks.layout (Iris.Std.insert tags s.nextTag .publicTag) mt)
      (callProjection (withCell s b vs).blocks.layout table) (withCell t b vt) (withCell s b vs) := by
  have projected := call_projection_after_alloc (value := vs) sourceVacant calls
  refine ⟨cell_domains old.heapDomain, blocks_after_alloc old.nextTag old.blocks,
    congrArg (· + 1) old.nextTag, old.nextCall, old.calls, ?_, ?_, ?_⟩
  · intro loc present
    by_cases here : loc.1 = b
    · have same := cell_present targetFresh here present
      subst loc
      left
      intro value found
      have equal : vt = value := by simpa [withCell] using found
      subst value
      exact ⟨vs, by simp [withCell], relatedValue⟩
    · have target : (withCell t b vt).heap loc = t.heap loc := cell_heap_other here
      have source : (withCell s b vs).heap loc = s.heap loc := cell_heap_other here
      rcases old.heap loc (by rwa [target] at present) with publicAt | privateAt
      · left
        simpa only [PublicAt, target, source] using publicAt
      · exact .inr (private_after_alloc here sourceVacant calls fresh privateAt)
  · intro c entries found
    rw [projected] at found
    exact old.live c entries found
  · rw [projected]
    exact old.uniqueOwner

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation
