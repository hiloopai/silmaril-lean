module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open Example18.Callee.Read.Scoped.Protected.Nested (Scope freshScope acquiredState AcquiresInner AcquiresBoth)
open Entry (initCall retagRoot ownCall OwnersBelow ReservedRetag)
open PhaseScheduler (Model)

theorem site_retag {m : Model} {loc changed : Location} {old oldChanged : Sparse.NumericTag}
    {root changedRoot : Sparse.Item} {t s : Sparse.State} {call : CallId}
    (site : Site m loc old root t s) (apart : loc.1 ≠ changed.1) :
    Site m loc old root (retagRoot t changed oldChanged call changedRoot)
      (retagRoot s changed oldChanged call changedRoot) :=
  { site with
    target := by simpa [retagRoot, replaceBlock, apart] using site.target
    source := by simpa [retagRoot, replaceBlock, apart] using site.source }

theorem bounds_outer {m : Model} {outer : Scope} {t s : Sparse.State}
    (held : outer.Live m t s) (bounds : OwnersBelow m.owners s.nextTag) :
    OwnersBelow (outer.model m).owners s.nextTag := by
  obtain ⟨tree, item, lookup, member, path, _, _⟩ := held.sourceFootprint.protectedEntry
  have layout : s.blocks.layout outer.location.1 = some (tree.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, lookup]
  have last : item.info.path.getLast? = some item.info.tag := by simp [Sparse.ItemInfo.path]
  have tag : item.info.tag = outer.via :=
    Option.some.inj (last.symm.trans (by rw [path]; rfl))
  have fresh := ((held.world.framed.wf.metadata.treeValid _ _ layout).2.2.2
     item.info (List.mem_map_of_mem member)).1
  intro c payload past loc own mem
  by_cases here : c = outer.call
  · have one : [([outer.old, outer.via], outer.location)] = payload := by
      simpa [Scope.model, ChildOwners, ownCall, here] using own
    subst payload
    cases List.mem_singleton.mp mem
    exact ⟨outer.via, rfl, tag ▸ fresh⟩
  · exact bounds c payload past loc (by simpa [Scope.model, ChildOwners, ownCall, here] using own) mem

private theorem site_model {m : Model} {outer : Scope} {loc : Location} {old : Sparse.NumericTag}
    {root : Sparse.Item} {t s : Sparse.State} (site : Site m loc old root t s)
    (apart : loc.1 ≠ outer.location.1) : Site (outer.model m) loc old root t s :=
  { site with publicByte := fun privateAt =>
    (private_or_site privateAt).elim site.publicByte (fun eq => apart (congrArg Prod.fst eq)) }

private theorem no_outer_on_inner {outer inner : Scope}
    (clear : inner.root.info.protector = none) (distinct : inner.call ≠ outer.call)
    {item : Sparse.Item} (member : item ∈ childTree inner.root inner.location inner.old inner.via inner.call) :
    item.info.protector.map Protector.call ≠ some outer.call := by
  simp only [childTree, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl
  · simp [clear]
  · simpa [Entry.reservedChild, Entry.newChild, retagProtector] using distinct

theorem outer_projection {outer inner : Scope} {before after : Sparse.State}
    (apart : inner.location.1 ≠ outer.location.1)
    (preserves : ∀ b, b ≠ inner.location.1 → after.blocks b = before.blocks b)
    (newTree : after.blocks inner.location.1 = some (childTree inner.root inner.location inner.old inner.via inner.call))
    (clear : inner.root.info.protector = none) (distinct : inner.call ≠ outer.call)
    (lookup : before.blocks outer.location.1 = some (childTree outer.root outer.location outer.old outer.via outer.call))
    (noOther : ∀ b tree, b ≠ outer.location.1 → before.blocks b = some tree →
      ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some outer.call)
    (footprint : ReservedRetag before outer.call [outer.old, outer.via] outer.location) :
    after.blocks outer.location.1 = some (childTree outer.root outer.location outer.old outer.via outer.call) ∧
      (∀ b tree, b ≠ outer.location.1 → after.blocks b = some tree →
        ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some outer.call) ∧
      ReservedRetag after outer.call [outer.old, outer.via] outer.location := by
  have framed := preserves outer.location.1 apart.symm
  have others (b : Block) (tree : Sparse.Tree) (different : b ≠ outer.location.1)
      (found : after.blocks b = some tree) (item : Sparse.Item) (member : item ∈ tree) :
      item.info.protector.map Protector.call ≠ some outer.call := by
    by_cases same : b = inner.location.1
    · subst b
      have treeEq := Option.some.inj (found.symm.trans newTree)
      exact no_outer_on_inner clear distinct (treeEq ▸ member)
    · exact noOther b tree different ((preserves b same).symm.trans found) item member
  refine ⟨framed.trans lookup, others, ?_, ?_⟩
  · obtain ⟨tree, item, found, member, path, protector, entry⟩ := footprint.protectedEntry
    exact ⟨tree, item, framed.trans found, member, path, protector, entry⟩
  · intro b tree found item member off protector entry
    have same : b = outer.location.1 := by
      by_cases equal : b = outer.location.1
      · exact equal
      · exact (others b tree equal found item member protector).elim
    subst b
    exact footprint.footprint _ _ (framed.symm.trans found) item member off protector entry

theorem acquire_inner {m : Model} {outer : Scope} {loc : Location} {old : Sparse.NumericTag}
    {root : Sparse.Item} {t s : Sparse.State} (held : outer.Live m t s)
    (site : Site m loc old root t s) (apart : loc.1 ≠ outer.location.1)
    (bounds : OwnersBelow m.owners s.nextTag) (openT openS tagT tagS : List Source.Frame) :
    AcquiresInner m outer loc old root t s openT openS tagT tagS := by
  let inner := freshScope s loc old root
  let base := outer.model m
  obtain ⟨startT, startUnique, startS, empty, wfT, ready, _⟩ :=
    Protected.open_child (m := base) held.world held.targetWF (site_model site apart) openT openS
  have acquired := Protected.acquire empty wfT ready (bounds_outer (s := s) held bounds) tagT tagS
  have live := acquired.2.2.2
  have different : inner.call ≠ outer.call := by
    intro same
    have absent := live.outside
    change (outer.model m).owners inner.call = none at absent
    simp [same, Scope.model, ChildOwners, ownCall] at absent
  obtain ⟨_, _, _, restored, wf, _, _⟩ := Callee.Read.Scoped.Protected.close live [] []
  let next (state : Sparse.State) := closed (retagRoot (initCall state) loc old inner.call root) inner.call
  have keeps (state : Sparse.State) (b : Block) (other : b ≠ inner.location.1) :
      (next state).blocks b = state.blocks b := by
    change b ≠ loc.1 at other
    simp [next, closed, retagRoot, initCall, replaceBlock, other]
  obtain ⟨treeT, otherT, footT⟩ := outer_projection (inner := inner) (after := next t)
    apart (keeps t) live.target live.rootClear different held.target held.targetOther held.targetFootprint
  obtain ⟨treeS, otherS, footS⟩ := outer_projection (inner := inner) (after := next s)
    apart (keeps s) live.source live.rootClear different held.source held.sourceOther held.sourceFootprint
  exact ⟨⟨startT, startUnique, startS⟩, acquired,
    ⟨live, ⟨restored, wf, held.outside, held.parent, treeT, treeS, held.rootPath,
      held.rootClear, held.rootActive, otherT, otherS, footT, footS, held.publicByte, held.otherStores⟩, apart⟩⟩

theorem acquire_both {m : Model} {outerLoc innerLoc : Location} {outerOld innerOld : Sparse.NumericTag}
    {outerRoot innerRoot : Sparse.Item} {t s : Sparse.State} (world : Parent m t s) (wfT : Source.StateWF t)
    (outerSite : Site m outerLoc outerOld outerRoot t s) (innerSite : Site m innerLoc innerOld innerRoot t s)
    (apart : innerLoc.1 ≠ outerLoc.1) (bounds : OwnersBelow m.owners s.nextTag)
    (outerOpenT outerOpenS outerTagT outerTagS innerOpenT innerOpenS innerTagT innerTagS : List Source.Frame) :
    AcquiresBoth m outerLoc innerLoc outerOld innerOld outerRoot innerRoot t s
      outerOpenT outerOpenS outerTagT outerTagS innerOpenT innerOpenS innerTagT innerTagS := by
  let outer := freshScope s outerLoc outerOld outerRoot
  obtain ⟨startT, unique, startS, empty, openedWF, site, _⟩ :=
    Callee.Read.Scoped.Protected.open_child world wfT outerSite outerOpenT outerOpenS
  have acquired := Callee.Read.Scoped.Protected.acquire empty openedWF site bounds outerTagT outerTagS
  have nextSite : Site m innerLoc innerOld innerRoot (acquiredState outer t) (acquiredState outer s) := by
    have opened : Site m innerLoc innerOld innerRoot (initCall t) (initCall s) := by
      obtain ⟨referent, cell, publicByte, allocated, target, source, tag, otherStores⟩ := innerSite
      exact ⟨referent, cell, publicByte, allocated, target, source, tag, otherStores⟩
    exact site_retag opened apart
  have nextBounds : OwnersBelow m.owners (acquiredState outer s).nextTag := by
    intro call payload tag loc lookup member
    obtain ⟨last, ends, before⟩ := bounds call payload tag loc lookup member
    exact ⟨last, ends, Nat.lt_succ_of_lt before⟩
  exact ⟨⟨startT, unique, startS⟩, acquired,
    acquire_inner acquired.2.2.2 nextSite apart nextBounds innerOpenT innerOpenS innerTagT innerTagS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested
