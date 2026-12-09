module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Directional
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (World heapletProjection callProjection)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

private theorem read_item {p : Sparse.Place} {calls : List CallId} {tree : Sparse.Tree}
    (stable : Materialized p calls tree) {item : Sparse.Item} (mem : item ∈ tree) :
    item.read calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets = some item := by
  have all : p.offsets.all (fun off =>
      (item.readAt calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off).isSome) = true := by
    apply List.all_eq_true.mpr
    intro off inside
    obtain ⟨entry, _, read⟩ := stable item mem off inside
    simp [read]
  simp only [Sparse.Item.read, all, ite_true, Option.some.injEq]
  congr 1
  funext off
  by_cases inside : off ∈ p.offsets
  · obtain ⟨entry, old, read⟩ := stable item mem off inside
    simp only [inside, ite_true, read, old]
  · simp [inside]

theorem read_blocks {p : Sparse.Place} {blocks : Sparse.Blocks} {calls : List CallId}
    {tree : Sparse.Tree} (found : blocks p.location.1 = some tree)
    (present : (tree.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true)
    (stable : Materialized p calls tree) :
    blocks.read calls p = some blocks := by
  have mapped : tree.mapM (fun item =>
      item.read calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets) = some tree := by
    apply List.mapM_eq_some_iff_forall₂.mpr
    have go (items : Sparse.Tree) (sub : ∀ item ∈ items, item ∈ tree) :
        List.Forall₂ (fun item next =>
          item.read calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets = some next)
          items items := by
      induction items with
      | nil => exact .nil
      | cons item rest ih =>
        exact .cons (read_item stable (sub item List.mem_cons_self))
          (ih (fun child mem => sub child (List.mem_cons_of_mem _ mem)))
    exact go tree (fun _ mem => mem)
  unfold Sparse.Blocks.read
  simp only [found, bind, Option.bind_some, present, ite_true, mapped, Option.pure_def, Option.some.injEq]
  funext b
  by_cases same : b = p.location.1
  · subst b
    simp [found]
  · simp [same]

private theorem tag_present {p : Sparse.Place} {blocks next : Sparse.Blocks} {calls : List CallId}
    {tree : Sparse.Tree} (found : blocks p.location.1 = some tree)
    (read : blocks.read calls p = some next) :
    (tree.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true := by
  unfold Sparse.Blocks.read at read
  simp only [found, bind, Option.bind_some] at read
  split at read
  · assumption
  · contradiction

private theorem read_entry {rel : Relation} {liveProt : Bool} {a b : LazyPermission}
    (related : ReadEntry rel liveProt a b)
    (source : applyAccessPerm .read rel liveProt a = some a) :
    applyAccessPerm .read rel liveProt b = some b := by
  cases related with
  | same => exact source
  | inactiveReserved init a b dead =>
    subst liveProt
    cases h : rel.isLocal <;> cases init <;> cases b <;>
      simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]
  | localDirectional init localRead related =>
    cases related with
    | active dead =>
      cases init <;> simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]
    | conflicted live =>
      cases init <;> simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]

private abbrev infoKey (info : Sparse.ItemInfo) : Tag × Option Protector :=
  (info.path, info.protector)

private theorem metadata {calls : List CallId} {direction : ProtectedWrite.Direction} {source target : Sparse.Tree}
    (related : ProtectedWrite.SparseTreeEqual calls direction source target) :
    (source.map Sparse.Item.info).map infoKey = (target.map Sparse.Item.info).map infoKey := by
  simpa [infoKey, List.map_map, Function.comp_def, Sparse.Item.project] using (related 0).metadata

private theorem path_tag (info : Sparse.ItemInfo) : info.path.getLastD 0 = info.tag := by
  simp [Sparse.ItemInfo.path]

private theorem tag_queries (tag : Sparse.NumericTag) (items : List Sparse.ItemInfo) :
    (items.any (fun info => info.tag == tag) =
      (items.map infoKey).any (fun key => key.1.getLastD 0 == tag)) ∧
    (Sparse.tagPath items tag =
      ((List.find? (fun key : Tag × Option Protector => key.1.getLastD 0 == tag)
        (items.map infoKey)).map Prod.fst).getD [tag]) := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons item rest ih =>
    constructor
    · simp only [List.map_cons, List.any_cons, infoKey, path_tag, ← ih.1]
    · simp only [Sparse.tagPath, List.find?_cons, List.map_cons, infoKey, path_tag]
      cases h : item.tag == tag
      · exact ih.2
      · rfl

private theorem target_item {source target : Sparse.Tree} {b : Sparse.Item}
    (eq : (source.map Sparse.Item.info).map infoKey = (target.map Sparse.Item.info).map infoKey)
    (mem : b ∈ target) :
    ∃ a ∈ source, a.info.path = b.info.path ∧ a.info.protector = b.info.protector := by
  have key : infoKey b.info ∈ (source.map Sparse.Item.info).map infoKey := by
    rw [eq]
    exact List.mem_map_of_mem (List.mem_map_of_mem mem)
  simp only [List.map_map, List.mem_map, Function.comp_apply] at key
  obtain ⟨a, member, same⟩ := key
  exact ⟨a, member, congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- Stable read access transfers from the source tree to the related target
tree, preserving the target map exactly. -/
theorem read_transfer {p : Sparse.Place} {sc tc : List CallId} {sb tb sb' : Sparse.Blocks}
    {st tt : Sparse.Tree} (callEq : sc = tc)
    (sourceAt : sb p.location.1 = some st) (targetAt : tb p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual sc .forwards st tt)
    (sourceStable : Materialized p sc st) (entries : ReadEntries p sc st tt)
    (sourceRead : sb.read sc p = some sb') :
    sb' = sb ∧ tb.read tc p = some tb := by
  subst tc
  have sourceTag := tag_present sourceAt sourceRead
  have keys := metadata related
  have targetTag : (tt.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true := by
    rw [(tag_queries p.tag (tt.map Sparse.Item.info)).1, ← keys,
      ← (tag_queries p.tag (st.map Sparse.Item.info)).1, sourceTag]
  have paths : Sparse.tagPath (st.map Sparse.Item.info) p.tag =
      Sparse.tagPath (tt.map Sparse.Item.info) p.tag := by
    rw [(tag_queries p.tag (st.map Sparse.Item.info)).2,
      (tag_queries p.tag (tt.map Sparse.Item.info)).2, keys]
  have targetStable : Materialized p sc tt := by
    intro b mem off inside
    obtain ⟨a, inSource, samePath, sameProtector⟩ := target_item keys mem
    obtain ⟨oldSource, sourceOld, sourceStep⟩ := sourceStable a inSource off inside
    obtain ⟨oldTarget, targetOld, compatible⟩ := entries a inSource b mem samePath off inside
    refine ⟨oldTarget, targetOld, ?_⟩
    have sourceEffective : a.effective off = oldSource := by simp [Sparse.Item.effective, sourceOld]
    have targetEffective : b.effective off = oldTarget := by simp [Sparse.Item.effective, targetOld]
    have sourceAt : applyAccessPerm .read
        (accessRelation a.info.path (Sparse.tagPath (st.map Sparse.Item.info) p.tag))
        (protectorActive sc a.info.protector) (a.effective off) = some (a.effective off) := by
      simpa only [Sparse.Item.readAt, sourceEffective] using sourceStep
    have access := read_entry compatible sourceAt
    simpa only [Sparse.Item.readAt, ← samePath, ← sameProtector, ← paths, targetEffective] using access
  exact ⟨Option.some.inj (sourceRead.symm.trans (read_blocks sourceAt sourceTag sourceStable)),
    read_blocks targetAt targetTag targetStable⟩

private theorem stable_entry_rel {calls : List CallId} {left right : Tree}
    {tag : Tag} {protector : Option Protector} {rel : Relation} {a b : LazyPermission}
    (entry : ReadEntry rel (protectorActive calls protector) a b) :
    ProtectedWrite.PermEqUpTo calls left right tag protector .forwards a b := by
  cases entry with
  | same => exact .refl _
  | inactiveReserved init a b inactive => exact .postProtector init a b inactive
  | localDirectional init _ ordered => exact .directional init ordered

theorem reserved_conflict_entry {calls : List CallId} {left right : Tree} {tag : Tag}
    {protector : Option Protector} {rel : Relation}
    (foreign : rel.isLocal = false) (live : protectorActive calls protector = true) :
    ProtectedWrite.PermEqUpTo calls left right tag protector .forwards
      ⟨.initialized, .reserved true⟩ ⟨.initialized, .reserved false⟩ ∧
    applyAccessPerm .read rel (protectorActive calls protector) ⟨.initialized, .reserved true⟩ =
      some ⟨.initialized, .reserved true⟩ ∧
    applyAccessPerm .read rel (protectorActive calls protector) ⟨.initialized, .reserved false⟩ =
      some ⟨.initialized, .reserved true⟩ := by
  refine ⟨.directional .initialized (.conflicted live), ?_, ?_⟩ <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign, live]

private theorem step_entry {calls : List CallId} {allowConflict : Bool}
    (tag : Tag) {protector : Option Protector} {rel : Relation} {a b : LazyPermission}
    (entry : UpdatingEntry rel (protectorActive calls protector) a b allowConflict)
    (source : applyAccessPerm .read rel (protectorActive calls protector) a = some a) :
    ∃ new, applyAccessPerm .read rel (protectorActive calls protector) b = some new ∧
      ∀ left right, ProtectedWrite.PermEqUpTo calls left right tag protector .forwards a new := by
  cases entry with
  | stable related => exact ⟨_, read_entry related source, fun _ _ => stable_entry_rel related⟩
  | freeze foreign inactive =>
    refine ⟨⟨.initialized, .frozen⟩, ?_, fun _ _ => .refl _⟩
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign, inactive]
  | conflict foreign live =>
    have run := reserved_conflict_entry (left := []) (right := []) (tag := tag) foreign live
    exact ⟨_, run.2.2, fun _ _ => .refl _⟩

private def updatedItem (calls : List CallId) (via : Tag) (offsets : List Int)
    (item : Sparse.Item) : Sparse.Item :=
  { item with entries := fun off => if off ∈ offsets then item.readAt calls via off else item.entries off }

private theorem mapped_reads (calls : List CallId) (via : Tag) (offsets : List Int) (tree : Sparse.Tree)
    (access : ∀ item ∈ tree, ∀ off ∈ offsets, ∃ entry, item.readAt calls via off = some entry) :
    tree.mapM (fun item => item.read calls via offsets) =
      some (tree.map (updatedItem calls via offsets)) := by
  induction tree with
  | nil => rfl
  | cons item rest ih =>
    have someAt : offsets.all (fun off => (item.readAt calls via off).isSome) = true := by
      apply List.all_eq_true.mpr
      intro off inside
      obtain ⟨entry, read⟩ := access item List.mem_cons_self off inside
      simp [read]
    have tail := ih (fun i mem off inside => access i (List.mem_cons_of_mem _ mem) off inside)
    have headRead : item.read calls via offsets = some (updatedItem calls via offsets item) := by
      simp only [Sparse.Item.read, someAt, ite_true, updatedItem]
    simp [List.mapM_cons, headRead, tail]

private theorem source_fixed_at {p : Sparse.Place} {calls : List CallId} {tree : Sparse.Tree}
    (sourceStable : Materialized p calls tree) {a : Sparse.Item} (ha : a ∈ tree)
    {off : Int} (inside : off ∈ p.offsets) :
    a.readAt calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off = some (a.effective off) := by
  obtain ⟨old, present, step⟩ := sourceStable a ha off inside
  simpa [Sparse.Item.effective, present] using step

theorem read_freezing_transfer {p : Sparse.Place} {allowConflict : Bool} {sc tc : List CallId} {sb tb sb' : Sparse.Blocks}
    {st tt : Sparse.Tree} (callEq : sc = tc)
    (sourceAt : sb p.location.1 = some st) (targetAt : tb p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual sc .forwards st tt)
    (sourceStable : Materialized p sc st) (entries : UpdatingEntries p sc st tt allowConflict)
    (sourceRead : sb.read sc p = some sb') :
    sb' = sb ∧ ∃ updated : Sparse.Tree,
      tb.read tc p = some (replaceBlock tb p.location.1 updated) ∧
      ProtectorEnd.BlockEqual sc (some st) (some updated) := by
  subst tc
  have sourceTag := tag_present sourceAt sourceRead
  have keys := metadata related
  have targetTag : (tt.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true := by
    rw [(tag_queries p.tag (tt.map Sparse.Item.info)).1, ← keys,
      ← (tag_queries p.tag (st.map Sparse.Item.info)).1, sourceTag]
  let via := Sparse.tagPath (tt.map Sparse.Item.info) p.tag
  have paths : Sparse.tagPath (st.map Sparse.Item.info) p.tag = via := by
    dsimp [via]
    rw [(tag_queries p.tag (st.map Sparse.Item.info)).2,
      (tag_queries p.tag (tt.map Sparse.Item.info)).2, keys]
  let after := updatedItem sc via p.offsets
  let updated := tt.map after
  have pair (a b : Sparse.Item) (ha : a ∈ st) (hb : b ∈ tt) (same : a.info.path = b.info.path)
      (prot : a.info.protector = b.info.protector) (off : Int) (inside : off ∈ p.offsets) :
      ∃ new, b.readAt sc via off = some new ∧
        ∀ left right, ProtectedWrite.PermEqUpTo sc left right a.info.path
          a.info.protector .forwards (a.effective off) new := by
    obtain ⟨old, oldAt, rel⟩ := entries a ha b hb same off inside
    have effective : b.effective off = old := by simp [Sparse.Item.effective, oldAt]
    have source := source_fixed_at sourceStable ha inside
    obtain ⟨new, read, post⟩ := step_entry a.info.path rel source
    have targetRead : b.readAt sc via off = some new := by
      simpa only [Sparse.Item.readAt, ← same, ← prot, ← paths, effective] using read
    exact ⟨new, targetRead, post⟩
  have targetItems := mapped_reads sc via p.offsets tt (by
    intro b hb off inside
    obtain ⟨a, ha, path, prot⟩ := target_item keys hb
    obtain ⟨new, read, _⟩ := pair a b ha hb path prot off inside
    exact ⟨new, read⟩)
  have targetRead : tb.read sc p = some (replaceBlock tb p.location.1 updated) := by
    unfold Sparse.Blocks.read
    simp only [targetAt, bind, Option.bind_some, targetTag, ite_true]
    change (tt.mapM (fun item => item.read sc via p.offsets) >>= _) = _
    rw [targetItems]
    rfl
  refine ⟨Option.some.inj (sourceRead.symm.trans (read_blocks sourceAt sourceTag sourceStable)),
    updated, targetRead, ?_⟩
  intro off
  have afterInfo (b : Sparse.Item) : (after b).info = b.info := rfl
  have stateMeta := (related off).metadata
  refine ⟨?_, ?_⟩
  · simpa only [updated, List.map_map, Function.comp_def, Sparse.Item.project, afterInfo] using stateMeta
  · intro a ha b hb same
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    rw [show updated = tt.map after from rfl, List.map_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    have oldPair := (related off).permissions _ (List.mem_map_of_mem ha0) _
      (List.mem_map_of_mem hb0) same
    refine ⟨oldPair.1, ?_⟩
    by_cases inside : off ∈ p.offsets
    · obtain ⟨new, read, post⟩ := pair a0 b0 ha0 hb0 same oldPair.1 off inside
      have effective : (after b0).effective off = new := by
        simp [after, updatedItem, Sparse.Item.effective, inside, read]
      change ProtectedWrite.PermEqUpTo sc _ _ _ _ .forwards (a0.effective off) ((after b0).effective off)
      rw [effective]
      exact post _ _
    · have projected : updated.map (Sparse.Item.project off) = tt.map (Sparse.Item.project off) := by
        rw [show updated = tt.map after from rfl, List.map_map]
        apply List.map_congr_left
        intro item _
        simp [after, updatedItem, Sparse.Item.project, Sparse.Item.effective, inside]
      have perm : (after b0).effective off = b0.effective off := by
        simp [after, updatedItem, Sparse.Item.effective, inside]
      rw [projected]
      change ProtectedWrite.PermEqUpTo sc _ _ _ _ .forwards (a0.effective off) ((after b0).effective off)
      rw [perm]
      exact oldPair.2

private theorem read_map {calls : List CallId} {via : Tag} {offsets : List Int}
    {tree next : Sparse.Tree}
    (read : tree.mapM (fun item => item.read calls via offsets) = some next) :
    next = tree.map (updatedItem calls via offsets) ∧
      ∀ item ∈ tree, ∀ off ∈ offsets, ∃ entry, item.readAt calls via off = some entry := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp read
  clear read
  induction aligned with
  | nil => simp
  | cons head _ ih =>
    unfold Sparse.Item.read at head
    split at head
    · rename_i all
      cases Option.some.inj head
      refine ⟨congrArg (List.cons _) ih.1, ?_⟩
      intro item mem off inside
      rcases List.mem_cons.mp mem with rfl | tail
      · have someAt := List.all_eq_true.mp all off inside
        exact Option.isSome_iff_exists.mp someAt
      · exact ih.2 item tail off inside
    · contradiction

private theorem read_selected_map {blocks next : Sparse.Blocks} {calls : List CallId} {p : Sparse.Place}
    (read : blocks.read calls p = some next) :
    ∃ tree : Sparse.Tree, blocks p.location.1 = some tree ∧
      (tree.map Sparse.Item.info).any (fun item => item.tag == p.tag) = true ∧
      let via := Sparse.tagPath (tree.map Sparse.Item.info) p.tag
      next = replaceBlock blocks p.location.1 (tree.map (updatedItem calls via p.offsets)) ∧
      ∀ item ∈ tree, ∀ off ∈ p.offsets, ∃ entry, item.readAt calls via off = some entry := by
  unfold Sparse.Blocks.read at read
  cases found : blocks p.location.1 with
  | none => simp [found, bind] at read
  | some tree =>
    simp only [found, bind, Option.bind_some] at read
    split at read
    · rename_i present
      let via := Sparse.tagPath (tree.map Sparse.Item.info) p.tag
      change (tree.mapM (fun item => item.read calls via p.offsets) >>= _) = some next at read
      cases access : tree.mapM (fun item => item.read calls via p.offsets) with
      | none => rw [access] at read
                contradiction
      | some updated =>
        simp only [access, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at read
        obtain ⟨mapped, items⟩ := read_map access
        exact ⟨tree, rfl, present, by rw [← read, mapped]; rfl, items⟩
    · contradiction

theorem read_outside {blocks next : Sparse.Blocks} {calls : List CallId} {p : Sparse.Place}
    {loc : Location} (read : blocks.read calls p = some next) (outside : loc ∉ p.locations) :
    ∃ f : Sparse.Item → Sparse.Item,
      next loc.1 = (blocks loc.1).map (List.map f) ∧
        (∀ item, (f item).info = item.info) ∧
        (∀ item, (f item).effective loc.2 = item.effective loc.2) := by
  obtain ⟨tree, found, _, rfl, _⟩ := read_selected_map read
  let via := Sparse.tagPath (tree.map Sparse.Item.info) p.tag
  by_cases same : loc.1 = p.location.1
  · have outsideOffset : loc.2 ∉ p.offsets := fun inside => outside (by
      have atLoc := List.mem_map_of_mem (f := fun off => (p.location.1, off)) inside
      simpa [Sparse.Place.locations, ← same, Prod.eta] using atLoc)
    refine ⟨updatedItem calls via p.offsets, ?_, fun _ => rfl, fun item => ?_⟩
    · simp only [replaceBlock, same, ite_true, found, Option.map_some, via]
    · simp [updatedItem, Sparse.Item.effective, outsideOffset]
  · exact ⟨id, by simp [replaceBlock, same], fun _ => rfl, fun _ => rfl⟩

private theorem read_inside {blocks next : Sparse.Blocks} {calls : List CallId} {p : Sparse.Place}
    {loc : Location} (read : blocks.read calls p = some next) (inside : loc ∈ p.locations) :
    ∃ (tree : Sparse.Tree) (via : Tag) (f : Sparse.Item → Sparse.Item),
      blocks loc.1 = some tree ∧ next loc.1 = some (tree.map f) ∧
      (∀ item, (f item).info = item.info) ∧
      ∀ item ∈ tree, item.readAt calls via loc.2 = some ((f item).effective loc.2) := by
  obtain ⟨off, covered, rfl⟩ := List.mem_map.mp inside
  obtain ⟨tree, found, _, rfl, items⟩ := read_selected_map read
  let via := Sparse.tagPath (tree.map Sparse.Item.info) p.tag
  refine ⟨tree, via, updatedItem calls via p.offsets, found, by simp [replaceBlock, via], fun _ => rfl, ?_⟩
  intro item member
  obtain ⟨entry, success⟩ := items item member off covered
  simp [updatedItem, Sparse.Item.effective, covered, via, success]

private theorem read_find {f : Sparse.Item → Sparse.Item} (info : ∀ item, (f item).info = item.info)
    (tree : Sparse.Tree) (tag : Sparse.NumericTag) :
    (tree.map f).find? (fun item => item.info.tag == tag) =
      (tree.find? (fun item => item.info.tag == tag)).map f := by
  induction tree with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, List.find?_cons, info]
    cases item.info.tag == tag <;> simp [ih]

private theorem read_projects {f : Sparse.Item → Sparse.Item} {off : Int}
    (info : ∀ item, (f item).info = item.info)
    (atOffset : ∀ item, (f item).effective off = item.effective off) (tree : Sparse.Tree) :
    (tree.map f).map (Sparse.Item.project off) = tree.map (Sparse.Item.project off) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro item _
  simp [Sparse.Item.project, info, atOffset]

private theorem project_read_range {calls : List CallId} {via : Tag} {offsets : List Int} {off : Int}
    (covered : off ∈ offsets) (tree : Sparse.Tree)
    (reads : ∀ item ∈ tree, ∃ entry, item.readAt calls via off = some entry) :
    (tree.map (Sparse.Item.project off)).mapM (fun node => node.applyAccess calls via .read) =
      some ((tree.map (updatedItem calls via offsets)).map (Sparse.Item.project off)) := by
  induction tree with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨entry, run⟩ := reads item List.mem_cons_self
    have step : (item.project off).applyAccess calls via .read =
        some ((updatedItem calls via offsets item).project off) := by
      change (item.readAt calls via off).map (fun perm => { item.project off with perm }) = _
      simp [run, updatedItem, Sparse.Item.project, Sparse.Item.effective, covered]
    have tail := ih (fun i mem => reads i (List.mem_cons_of_mem _ mem))
    simp [List.mapM_cons, step, tail]

private theorem projected_read_parents {t : Sparse.State} {block : Block} {tree : Sparse.Tree} {off : Int}
    (wf : Source.StateWF t) (found : t.blocks block = some tree) :
    ∀ parent ∈ tree.map (Sparse.Item.project off), ∀ item ∈ tree.map (Sparse.Item.project off),
      parent.tag <+: item.tag → item.perm.init = .initialized →
      parent.perm.init = .initialized ∧
        (protectorActive t.calls item.protector = true → parent.perm.permission ≠ .disabled) := by
  intro parent hp item hi ancestry initialized
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
  have layout : t.blocks.layout block = some (tree.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, found]
  have unique : (tree.map (·.info.tag)).Nodup := by
    simpa [List.map_map, Function.comp_def] using (wf.metadata.treeValid _ _ layout).2.1
  have parentChild := Example18.child_or_self_of_prefix unique ha hb ancestry
  exact ⟨wf.moreInit _ _ found a ha b hb parentChild off initialized,
    wf.protectedParents _ _ found a ha b hb parentChild off initialized⟩

theorem read_range_exists {p : Sparse.Place} {calls : List CallId} {direction : ProtectedWrite.Direction}
    {source nextS : Sparse.Blocks} {t : Sparse.State} {st tt : Sparse.Tree}
    (commonCalls : calls = t.calls) (sourceAt : source p.location.1 = some st)
    (targetAt : t.blocks p.location.1 = some tt) (targetWF : Source.StateWF t)
    (related : ProtectedWrite.SparseTreeEqual calls direction st tt)
    (sourceRead : source.read calls p = some nextS) :
    ∃ nextT, t.blocks.read t.calls p = some nextT := by
  subst calls
  obtain ⟨old, located, present, _, sourceItems⟩ := read_selected_map sourceRead
  cases Option.some.inj (located.symm.trans sourceAt)
  have keys := metadata related
  have paths : Sparse.tagPath (st.map Sparse.Item.info) p.tag =
      Sparse.tagPath (tt.map Sparse.Item.info) p.tag := by
    rw [(tag_queries p.tag (st.map Sparse.Item.info)).2,
      (tag_queries p.tag (tt.map Sparse.Item.info)).2, keys]
  have targetTag : (tt.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true := by
    rw [(tag_queries p.tag (tt.map Sparse.Item.info)).1, ← keys,
      ← (tag_queries p.tag (st.map Sparse.Item.info)).1, present]
  let via := Sparse.tagPath (tt.map Sparse.Item.info) p.tag
  have everyTarget : ∀ item ∈ tt, ∀ off ∈ p.offsets, ∃ entry, item.readAt t.calls via off = some entry := by
    intro item mem off covered
    have readSource := project_read_range covered st (fun i hm => sourceItems i hm off covered)
    rw [paths] at readSource
    obtain ⟨next, readTarget⟩ := read_tree_exists (related off) readSource
      (projected_read_parents targetWF targetAt)
    obtain ⟨item', _, _, _, run⟩ := read_image readTarget (List.mem_map_of_mem (f := Sparse.Item.project off) mem)
    exact ⟨item'.perm, run⟩
  have mapped := mapped_reads t.calls via p.offsets tt everyTarget
  refine ⟨replaceBlock t.blocks p.location.1 (tt.map (updatedItem t.calls via p.offsets)), ?_⟩
  simp only [Sparse.Blocks.read, targetAt, bind, Option.bind_some, targetTag, ite_true]
  change (tt.mapM (fun item => item.read t.calls via p.offsets) >>= _) = _
  rw [mapped]
  rfl

private theorem target_scan_exists {source target : Sparse.Heap} {locs : List Location} {values : Sparse.Value}
    (heapDomain : ∀ loc, (source loc).isSome = (target loc).isSome)
    (scan : locs.mapM source = some values) : ∃ targetVals, locs.mapM target = some targetVals := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp scan
  clear scan
  induction aligned with
  | nil => exact ⟨[], rfl⟩
  | @cons loc value tail oldTail head restAligned ih =>
    have present : (target loc).isSome = true := by rw [← heapDomain, head]; rfl
    obtain ⟨byte, lookup⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨rest, read⟩ := ih
    exact ⟨byte :: rest, by simp [List.mapM_cons, lookup, read]⟩

theorem copy_exists {scalar : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s back : Sparse.State} {p : Sparse.Place} {values : Sparse.Value}
    (related : StateRel scalar view owners t s) (targetWF : Source.StateWF t)
    (sourceCopy : s.copy p = some (values, back)) :
    ∃ vt next, t.copy p = some (vt, next) := by
  by_cases zero : p.size = 0
  · exact ⟨[], t, Sparse.State.copy_zero _ _ zero⟩
  obtain ⟨scanS, blocks, sourceRead, _⟩ := (Sparse.State.copy_positive_iff _ _ _ _ zero).mp sourceCopy
  obtain ⟨st, sourceAt, _, _⟩ := read_selected_map sourceRead
  have treePair := related.blocks p.location.1
  rw [sourceAt] at treePair
  cases targetAt : t.blocks p.location.1 with
  | none => simp [targetAt, ProtectorEnd.BlockEqual] at treePair
  | some tt =>
    obtain ⟨tb, targetRead⟩ := read_range_exists related.calls sourceAt targetAt targetWF
      (by simpa only [targetAt, ProtectorEnd.BlockEqual] using treePair) sourceRead
    obtain ⟨vt, scanT⟩ := target_scan_exists related.heapDomain scanS
    exact ⟨vt, { t with blocks := tb },
      (Sparse.State.copy_positive_iff _ _ _ _ zero).mpr ⟨scanT, tb, targetRead, rfl⟩⟩

theorem read_range_preserves_relation {p : Sparse.Place} {calls : List CallId}
    {direction : ProtectedWrite.Direction} {source target nextS nextT : Sparse.Blocks}
    {st tt : Sparse.Tree} (sourceAt : source p.location.1 = some st) (targetAt : target p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual calls direction st tt)
    (sourceRead : source.read calls p = some nextS) (targetRead : target.read calls p = some nextT) :
    ∃ st' tt', nextS = replaceBlock source p.location.1 st' ∧ nextT = replaceBlock target p.location.1 tt' ∧
      ProtectedWrite.SparseTreeEqual calls direction st' tt' := by
  obtain ⟨st0, sourceBefore, _, rfl, sourceItems⟩ := read_selected_map sourceRead
  obtain ⟨tt0, targetBefore, _, rfl, targetItems⟩ := read_selected_map targetRead
  cases Option.some.inj (sourceBefore.symm.trans sourceAt)
  cases Option.some.inj (targetBefore.symm.trans targetAt)
  have keys := metadata related
  have paths : Sparse.tagPath (st.map Sparse.Item.info) p.tag =
      Sparse.tagPath (tt.map Sparse.Item.info) p.tag := by
    rw [(tag_queries p.tag (st.map Sparse.Item.info)).2,
      (tag_queries p.tag (tt.map Sparse.Item.info)).2, keys]
  refine ⟨_, _, rfl, rfl, ?_⟩
  intro off
  by_cases covered : off ∈ p.offsets
  · have left := project_read_range covered st (fun i mem => sourceItems i mem off covered)
    have right := project_read_range covered tt (fun i mem => targetItems i mem off covered)
    rw [paths] at left ⊢
    exact read_tree_relation (related off) left right
  · have atOffset (via : Tag) (item : Sparse.Item) :
        (updatedItem calls via p.offsets item).effective off = item.effective off := by
      simp [updatedItem, Sparse.Item.effective, covered]
    rw [read_projects (f := updatedItem calls (Sparse.tagPath (st.map Sparse.Item.info) p.tag) p.offsets)
      (fun _ => rfl) (atOffset _) st,
      read_projects (f := updatedItem calls (Sparse.tagPath (tt.map Sparse.Item.info) p.tag) p.offsets)
        (fun _ => rfl) (atOffset _) tt]
    exact related off

theorem read_blocks_preserve_relation {p : Sparse.Place} {calls : List CallId}
    {source target nextS nextT : Sparse.Blocks}
    (related : ProtectorEnd.BlocksEqual calls source target)
    (sourceRead : source.read calls p = some nextS) (targetRead : target.read calls p = some nextT) :
    ProtectorEnd.BlocksEqual calls nextS nextT := by
  obtain ⟨st, sourceAt, _, _⟩ := read_selected_map sourceRead
  obtain ⟨tt, targetAt, _, _⟩ := read_selected_map targetRead
  have trees : ProtectedWrite.SparseTreeEqual calls .forwards st tt := by
    simpa only [sourceAt, targetAt, ProtectorEnd.BlockEqual] using related p.location.1
  obtain ⟨st', tt', rfl, rfl, after⟩ :=
    read_range_preserves_relation sourceAt targetAt trees sourceRead targetRead
  intro block
  by_cases atBlock : block = p.location.1
  · subst block
    simpa only [replaceBlock, ite_true, ProtectorEnd.BlockEqual] using after
  · simpa only [replaceBlock, atBlock, ite_false] using related block

private theorem read_call_location {t : Sparse.State} {blocks : Sparse.Blocks}
    {c : CallId} {tag : Sparse.NumericTag} {loc : Location}
    (old : CallResource.ProtectedAt t c tag loc)
    (mapped : ∃ f : Sparse.Item → Sparse.Item,
      blocks loc.1 = (t.blocks loc.1).map (List.map f) ∧
        (∀ item, (f item).info = item.info) ∧
        (∀ item, (f item).effective loc.2 = item.effective loc.2)) :
    CallResource.ProtectedAt { t with blocks } c tag loc := by
  obtain ⟨f, outside, info, atOffset⟩ := mapped
  obtain ⟨tree, writer, located, found, protector, live⟩ := old.item
  refine ⟨old.live, old.fresh, tree.map f, f writer, ?_, ?_, ?_, ?_⟩
  · simp [outside, located]
  · simp [read_find info, found]
  · simpa only [info] using protector
  · simpa only [TagView.Live, atOffset] using live

private theorem read_reserved_outside {t : Sparse.State} {blocks : Sparse.Blocks}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (old : ReadReservedControl t loc tag value)
    (mapped : ∃ f : Sparse.Item → Sparse.Item,
      blocks loc.1 = (t.blocks loc.1).map (List.map f) ∧
        (∀ item, (f item).info = item.info) ∧
        (∀ item, (f item).effective loc.2 = item.effective loc.2)) :
    ReadReservedControl { t with blocks } loc tag value := by
  obtain ⟨f, outside, info, atOffset⟩ := mapped
  obtain ⟨heap, tree, writer, located, found, active, shape⟩ := old
  refine ⟨heap, tree.map f, f writer, ?_, ?_, ?_, ?_⟩
  · simp [outside, located]
  · simp [read_find info, found]
  · simpa only [info] using active
  · simpa only [read_projects info atOffset, info] using shape

private theorem read_tag_location {t : Sparse.State} {blocks : Sparse.Blocks}
    {kind : TagView.Kind} {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (old : TagView.Mixed.Control kind t loc tag value)
    (mapped : ∃ f : Sparse.Item → Sparse.Item,
      blocks loc.1 = (t.blocks loc.1).map (List.map f) ∧
        (∀ item, (f item).info = item.info) ∧
        (∀ item, (f item).effective loc.2 = item.effective loc.2)) :
    TagView.Mixed.Control kind { t with blocks } loc tag value := by
  obtain ⟨f, outside, info, atOffset⟩ := mapped
  cases kind with
  | localTag =>
    obtain ⟨heap, item, found, same, protector, effective⟩ := old
    refine ⟨heap, f item, ?_, ?_, ?_, ?_⟩
    · simp [outside, found]
    · simpa only [info] using same
    · simpa only [info] using protector
    · simpa only [atOffset] using effective
  | active =>
    obtain ⟨heap, tree, writer, located, found, active, shape⟩ := old
    refine ⟨heap, tree.map f, f writer, ?_, ?_, ?_, ?_⟩
    · simp [outside, located]
    · simp [read_find info, found]
    · simpa only [info] using active
    · simpa only [read_projects info atOffset, info] using shape
  | reserved =>
    obtain ⟨heap, tree, writer, located, found, active, shape⟩ := old
    refine ⟨heap, tree.map f, f writer, ?_, ?_, ?_, ?_⟩
    · simp [outside, located]
    · simp [read_find info, found]
    · simpa only [info] using active
    · simpa only [read_projects info atOffset, info] using shape
  | publicTag =>
    intro nextTree located nextItem mem named live
    change blocks loc.1 = some nextTree at located
    rw [outside] at located
    cases found : t.blocks loc.1 with
    | none => simp [found] at located
    | some tree =>
      have treeEq : tree.map f = nextTree := by simpa [found] using located
      subst nextTree
      obtain ⟨item, oldMem, rfl⟩ := List.mem_map.mp mem
      have namedOld : item.info.tag = tag := by simpa only [info] using named
      have liveOld : TagView.Live item loc.2 := by simpa only [TagView.Live, atOffset] using live
      obtain ⟨own, heap⟩ := old tree found item oldMem namedOld liveOld
      refine ⟨⟨by simpa only [atOffset] using own.1, ?_⟩, heap⟩
      intro other member
      obtain ⟨oldOther, oldMember, rfl⟩ := List.mem_map.mp member
      simpa only [info, atOffset] using own.2 oldOther oldMember

theorem read_calls_outside {maps : Maps} {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (frame : ReadRangeFrame maps p) (read : t.blocks.read t.calls p = some blocks)
    (old : CallResource.Interprets maps.calls t) :
    CallResource.Interprets maps.calls { t with blocks } := by
  refine ⟨old.live, old.fresh, ?_, old.unique⟩
  intro c payload tag locations loc kind callAt tagAt locAt
  obtain ⟨kindEq, actual⟩ := old.entries callAt tagAt locAt
  exact ⟨kindEq, read_call_location actual (read_outside read (frame.calls callAt tagAt locAt))⟩

theorem read_views_outside {maps : Maps} {t s : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (frame : ReadRangeFrame maps p) (read : t.blocks.read t.calls p = some blocks)
    (old : TagView.Mixed.Interpretation maps.tags maps.target maps.source t s) :
    TagView.Mixed.Interpretation maps.tags maps.target maps.source { t with blocks } s := by
  refine ⟨old.fresh, ⟨old.target.kind, old.target.oneBlock, ?_⟩, old.source, old.domains⟩
  intro tag loc value kind tagAt byteAt
  have outside : loc ∉ p.locations := fun inside => by rw [frame.views tag loc inside] at byteAt; contradiction
  exact read_tag_location (old.target.control tagAt byteAt) (read_outside read outside)

private theorem read_permissions {rel : Relation} {liveProt : Bool} {old new : LazyPermission}
    (run : applyAccessPerm .read rel liveProt old = some new) :
    (old.init = .initialized → new.init = .initialized) ∧
    (old.permission = .disabled → new.permission = .disabled) ∧
    (old = ⟨.initialized, .frozen⟩ → new = ⟨.initialized, .frozen⟩) ∧
    (new.permission = .active → old.permission = .active) ∧
    (old.WellFormed → new.permission = .disabled → old.permission = .disabled) := by
  cases old with
  | mk init perm =>
    cases h : rel.isLocal <;> cases liveProt <;> cases init <;> cases perm <;>
      simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit, LazyPermission.WellFormed, bind]
    all_goals try split at run
    all_goals (subst_vars; simp_all)
    all_goals (cases run; simp)

theorem read_public_inside {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (read : t.blocks.read t.calls p = some blocks) (inside : loc ∈ p.locations)
    (wf : ∀ tree, t.blocks loc.1 = some tree → ∀ item ∈ tree, (item.effective loc.2).WellFormed)
    (old : TagView.PublicControl t loc tag value) :
    TagView.PublicControl { t with blocks } loc tag value := by
  obtain ⟨tree, via, f, found, after, info, updated⟩ := read_inside read inside
  intro nextTree located nextItem mem named live
  change blocks loc.1 = some nextTree at located
  cases Option.some.inj (located.symm.trans after)
  obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
  have namedOld : item.info.tag = tag := by simpa only [info] using named
  have facts := read_permissions (updated item member)
  have liveOld : TagView.Live item loc.2 := fun initialized disabled =>
    live (facts.1 initialized) (facts.2.1 disabled)
  obtain ⟨own, heap⟩ := old tree found item member namedOld liveOld
  refine ⟨⟨facts.2.2.1 own.1, ?_⟩, heap⟩
  intro nextOther otherMem
  obtain ⟨other, otherOld, rfl⟩ := List.mem_map.mp otherMem
  simp only [info]
  have oldOthers := own.2 other otherOld
  have otherFacts := read_permissions (updated other otherOld)
  cases edge : accessRelation other.info.path item.info.path <;> rw [edge] at oldOthers
  · exact True.intro
  · exact fun disabled => oldOthers (otherFacts.2.2.2.2 (wf tree found other otherOld) disabled)
  · exact fun active => oldOthers (otherFacts.2.2.2.1 active)
  · exact fun active => oldOthers (otherFacts.2.2.2.1 active)

theorem read_reserved_of_strict {t : Sparse.State} {loc : Location}
    {tag : Sparse.NumericTag} {value : Sparse.Scalar} (old : TagView.Mixed.ReservedControl t loc tag value) :
    ReadReservedControl t loc tag value := by
  obtain ⟨heap, tree, writer, located, writerAt, live, shape⟩ := old
  refine ⟨heap, tree, writer, located, writerAt, live, ?_⟩
  intro item mem
  have before := shape item mem
  cases edge : accessRelation item.tag writer.info.path <;> simp only [edge] at before ⊢
  · exact ⟨false, before⟩
  · simp [before]
  · rename_i immediate
    cases immediate <;> exact before
  · exact before

private theorem read_reserved_perm {rel : Relation} {live conflicted : Bool} {next : LazyPermission}
    (read : applyAccessPerm .read rel live ⟨.initialized, .reserved conflicted⟩ = some next) :
    next = ⟨.initialized, .reserved (conflicted || (!rel.isLocal && live))⟩ := by
  cases localRead : rel.isLocal <;> cases live <;> cases conflicted <;>
    simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] using read.symm

theorem read_reserved_inside {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (read : t.blocks.read t.calls p = some blocks) (inside : loc ∈ p.locations)
    (wf : Source.StateWF t) (old : ReadReservedControl t loc tag value) :
    ReadReservedControl { t with blocks } loc tag value := by
  obtain ⟨tree, via, f, found, after, info, updated⟩ := read_inside read inside
  obtain ⟨heap, oldTree, writer, located, writerAt, live, shape⟩ := old
  cases Option.some.inj (located.symm.trans found)
  refine ⟨heap, tree.map f, f writer, after, ?_, ?_, ?_⟩
  · simp [read_find info, writerAt]
  · simpa only [info] using live
  · intro node mem
    rw [List.map_map] at mem
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
    have before := shape (item.project loc.2) (List.mem_map_of_mem member)
    have access := updated item member
    have facts := read_permissions access
    have wellFormed := Source.effective_wf (wf.items _ _ found item member) loc.2
    simp only [Function.comp_apply, Sparse.Item.project, info] at before ⊢
    cases edge : accessRelation item.info.path writer.info.path <;> simp only [edge] at before ⊢
    · obtain ⟨conflicted, oldPerm⟩ := before
      unfold Sparse.Item.readAt at access
      rw [oldPerm] at access
      exact ⟨_, read_reserved_perm access⟩
    · exact fun disabled => before (facts.2.2.2.2 wellFormed disabled)
    · rename_i immediate
      cases immediate
      · trivial
      · exact facts.2.1 before
    · cases init : ((f item).effective loc.2).init
      · exact Or.inl rfl
      · refine Or.inr (fun active => ?_)
        have wasActive := facts.2.2.2.1 active
        rcases before with lazyEntry | notActive
        · rw [wellFormed wasActive] at lazyEntry
          cases lazyEntry
        · exact notActive wasActive

private theorem live_after_read {rel : Relation} {old new : LazyPermission}
    (run : applyAccessPerm .read rel true old = some new) :
    new.init = .initialized → new.permission ≠ .disabled := by
  unfold applyAccessPerm at run
  cases inner : applyAccessPermInner .read rel true old.permission with
  | none => simp [inner, bind] at run
  | some permission =>
    simp only [inner, bind, Option.bind_some, Bool.true_and] at run
    split at run
    · contradiction
    · rename_i guard
      cases Option.some.inj run
      intro init disabled
      exact guard (by simpa only [Bool.and_eq_true, beq_iff_eq] using And.intro init disabled)

theorem read_protector {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId}
    (read : t.blocks.read t.calls p = some blocks) (old : CallResource.ProtectedAt t c tag loc) :
    CallResource.ProtectedAt { t with blocks } c tag loc := by
  by_cases inside : loc ∈ p.locations
  · obtain ⟨tree, via, f, found, after, info, updated⟩ := read_inside read inside
    obtain ⟨oldTree, item, located, selected, protector, _⟩ := old.item
    cases Option.some.inj (located.symm.trans found)
    have member := List.mem_of_find?_eq_some selected
    have active : protectorActive t.calls item.info.protector = true := by
      simp [protector, protectorActive, old.live]
    refine ⟨old.live, old.fresh, tree.map f, f item, after, ?_, ?_, ?_⟩
    · simp [read_find info, selected]
    · simpa only [info] using protector
    · exact live_after_read (by simpa only [Sparse.Item.readAt, active] using updated item member)
  · exact read_call_location old (read_outside read inside)

theorem read_calls {maps : Maps} {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (read : t.blocks.read t.calls p = some blocks) (old : CallResource.Interprets maps.calls t) :
    CallResource.Interprets maps.calls { t with blocks } := by
  refine ⟨old.live, old.fresh, ?_, old.unique⟩
  intro c payload tag locations loc kind callAt tagAt locAt
  obtain ⟨kindEq, actual⟩ := old.entries callAt tagAt locAt
  exact ⟨kindEq, read_protector read actual⟩

theorem read_views {maps : Maps} {t s : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (control : ReadPublicControl maps t p) (read : t.blocks.read t.calls p = some blocks)
    (old : TagView.Mixed.Interpretation maps.tags maps.target maps.source t s) :
    TagView.Mixed.Interpretation maps.tags maps.target maps.source { t with blocks } s := by
  refine ⟨old.fresh, ⟨old.target.kind, old.target.oneBlock, ?_⟩, old.source, old.domains⟩
  intro tag loc value kind tagAt byteAt
  have held := old.target.control tagAt byteAt
  by_cases inside : loc ∈ p.locations
  · obtain ⟨rfl, wf⟩ := control.touched tagAt byteAt inside
    exact read_public_inside read inside wf held
  · exact read_tag_location held (read_outside read inside)

private theorem public_control_of_range {maps : Maps} {t : Sparse.State} {p : Sparse.Place}
    (frame : ReadRangeFrame maps p) : ReadPublicControl maps t p := by
  constructor
  intro tag loc value kind _ byteAt inside
  rw [frame.views tag loc inside] at byteAt
  contradiction

private theorem accessed_item {tree : Sparse.Tree} {tag : Sparse.NumericTag}
    (present : (tree.map Sparse.Item.info).any (fun item => item.tag == tag) = true) :
    ∃ item ∈ tree, item.info.tag = tag ∧ Sparse.tagPath (tree.map Sparse.Item.info) tag = item.info.path := by
  let infos := tree.map Sparse.Item.info
  change (infos.any _) = true at present
  cases found : infos.find? (fun info => info.tag == tag) with
  | none =>
    obtain ⟨info, member, equal⟩ := List.any_eq_true.mp present
    exact ((List.find?_eq_none.mp found) info member equal).elim
  | some info =>
    obtain ⟨item, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have equal := List.find?_some found
    exact ⟨item, mem, by simpa using equal, by simp [Sparse.tagPath, ← show infos = tree.map Sparse.Item.info from rfl, found]⟩

private theorem local_read_with_disabled_children {t : Sparse.State} {tree : Sparse.Tree}
    {p : Sparse.Place} {off : Int} {writer : Sparse.Item}
    (covered : off ∈ p.offsets)
    (present : (tree.map Sparse.Item.info).any (fun item => item.tag == p.tag) = true)
    (children : ProtectedWrite.HasImmediateChildren (tree.map (·.info.path)) writer.info.path)
    (reads : ∀ item ∈ tree, ∀ off ∈ p.offsets,
      ∃ entry, item.readAt t.calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off = some entry)
    (childDisabled : ∀ item ∈ tree, accessRelation item.info.path writer.info.path = .ancestor true →
      (item.effective off).permission = .disabled)
    (localRead : (accessRelation writer.info.path (Sparse.tagPath (tree.map Sparse.Item.info) p.tag)).isLocal = true) :
    writer.info.tag = p.tag := by
  obtain ⟨accessed, accessedMem, accessedTag, path⟩ := accessed_item present
  rw [path] at localRead
  by_cases same : writer.info.path = accessed.info.path
  · simpa only [path_tag, accessedTag] using congrArg (fun path => path.getLastD 0) same
  · have ancestor := (accessRelation_isLocal_iff _ _).mp localRead
    have strict := (accessRelation_isFromAncestor_iff _ _).mpr ⟨ancestor, Ne.symm same⟩
    obtain ⟨childPath, member, immediate, childPrefix⟩ :=
      children accessed.info.path (List.mem_map_of_mem accessedMem) strict
    obtain ⟨child, childMem, rfl⟩ := List.mem_map.mp member
    have disabled := childDisabled child childMem immediate
    obtain ⟨entry, success⟩ := reads child childMem off covered
    have childLocal := (accessRelation_isLocal_iff _ _).mpr childPrefix
    have refused : child.readAt t.calls accessed.info.path off = none := by
      simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner, childLocal, disabled]
    rw [path, refused] at success
    contradiction

private theorem active_view_unread {t : Sparse.State} {tree : Sparse.Tree} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (covered : loc.1 = p.location.1 ∧ loc.2 ∈ p.offsets)
    (oldTree : t.blocks p.location.1 = some tree)
    (present : (tree.map Sparse.Item.info).any (fun item => item.tag == p.tag) = true)
    (children : ∀ item ∈ tree, ProtectedWrite.HasImmediateChildren (tree.map (·.info.path)) item.info.path)
    (reads : ∀ item ∈ tree, ∀ off ∈ p.offsets,
      ∃ entry, item.readAt t.calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off = some entry)
    (control : TagView.Mixed.ActiveControl t loc tag value) :
    tag = p.tag := by
  obtain ⟨_, physicalTree, writer, located, writerAt, live, shape⟩ := control
  rw [covered.1, oldTree] at located
  cases Option.some.inj located
  obtain ⟨accessed, accessedMem, accessedTag, path⟩ := accessed_item present
  have writerMem := List.mem_of_find?_eq_some writerAt
  have writerTag : writer.info.tag = tag := by simpa using List.find?_some writerAt
  have self : accessRelation writer.info.path writer.info.path = .self := by simp [accessRelation]
  have active : writer.effective loc.2 = ⟨.initialized, .active⟩ := by
    have check := shape (writer.project loc.2) (List.mem_map_of_mem writerMem)
    simpa only [Sparse.Item.project, self] using check
  obtain ⟨post, successful⟩ := reads writer writerMem loc.2 covered.2
  have localRead : (accessRelation writer.info.path accessed.info.path).isLocal = true := by
    cases same : (accessRelation writer.info.path accessed.info.path).isLocal with
    | true => rfl
    | false =>
      have refused : writer.readAt t.calls accessed.info.path loc.2 = none := by
        simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner, afterAccessInit, active, same, live]
      rw [path, refused] at successful
      contradiction
  rw [← path] at localRead
  rw [← writerTag]
  apply local_read_with_disabled_children (t := t) covered.2 present
    (children writer writerMem) reads ?_ localRead
  intro child childMem immediate
  have check := shape (child.project loc.2) (List.mem_map_of_mem childMem)
  simpa only [Sparse.Item.project, immediate] using check

private theorem reserved_at {tree : Sparse.Tree} {writer : Sparse.Item} {off : Int}
    (member : writer ∈ tree)
    (shape : TagView.Mixed.ReservedShape (tree.map (Sparse.Item.project off)) writer.info.path) :
    writer.effective off = ⟨.initialized, .reserved false⟩ := by
  have check := shape (writer.project off) (List.mem_map_of_mem member)
  simpa [Sparse.Item.project, accessRelation] using check

private theorem reserved_read_is_foreign {t : Sparse.State} {tree : Sparse.Tree}
    {p : Sparse.Place} {off : Int} {writer : Sparse.Item}
    (found : t.blocks p.location.1 = some tree) (wf : Source.StateWF t)
    (covered : off ∈ p.offsets)
    (present : (tree.map Sparse.Item.info).any (fun item => item.tag == p.tag) = true)
    (reads : ∀ item ∈ tree, ∀ off ∈ p.offsets,
      ∃ entry, item.readAt t.calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off = some entry)
    (shape : TagView.Mixed.ReservedShape (tree.map (Sparse.Item.project off)) writer.info.path)
    (different : writer.info.tag ≠ p.tag) :
    (accessRelation writer.info.path (Sparse.tagPath (tree.map Sparse.Item.info) p.tag)).isLocal = false := by
  cases localRead : (accessRelation writer.info.path (Sparse.tagPath (tree.map Sparse.Item.info) p.tag)).isLocal
  · rfl
  · apply (different (local_read_with_disabled_children (t := t) covered present
      (Example18.immediate_children wf found writer.info.path) reads ?_ localRead)).elim
    intro child childMem immediate
    have check := shape (child.project off) (List.mem_map_of_mem childMem)
    simpa only [Sparse.Item.project, immediate] using check

theorem read_distinct_conflicts_reserved {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (read : t.blocks.read t.calls p = some blocks) (inside : loc ∈ p.locations)
    (different : tag ≠ p.tag) (wf : Source.StateWF t)
    (old : TagView.Mixed.ReservedControl t loc tag value) :
    (∃ tree writer, blocks loc.1 = some tree ∧
      tree.find? (fun item => item.info.tag == tag) = some writer ∧
      writer.effective loc.2 = ⟨.initialized, .reserved true⟩) ∧
    ¬ TagView.Mixed.ReservedControl { t with blocks } loc tag value := by
  obtain ⟨off, covered, rfl⟩ := List.mem_map.mp inside
  obtain ⟨tree, found, present, rfl, reads⟩ := read_selected_map read
  obtain ⟨_, oldTree, writer, located, writerAt, live, shape⟩ := old
  cases Option.some.inj (located.symm.trans found)
  have member := List.mem_of_find?_eq_some writerAt
  have named : writer.info.tag = tag := by simpa using List.find?_some writerAt
  have foreign := reserved_read_is_foreign found wf covered present reads shape (named ▸ different)
  let f := updatedItem t.calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets
  have after : replaceBlock t.blocks p.location.1 (tree.map f) p.location.1 = some (tree.map f) := by
    simp [replaceBlock]
  have writerAfter : (tree.map f).find? (fun item => item.info.tag == tag) = some (f writer) := by
    rw [read_find (f := f) (fun _ => rfl), writerAt]
    rfl
  have readAt : writer.readAt t.calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off =
      some ⟨.initialized, .reserved true⟩ := by
    simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner, afterAccessInit,
      reserved_at member shape, live, foreign]
  have conflicted : (f writer).effective off = ⟨.initialized, .reserved true⟩ := by
    simp [f, updatedItem, covered, readAt, Sparse.Item.effective]
  refine ⟨⟨_, _, after, writerAfter, conflicted⟩, ?_⟩
  rintro ⟨_, nextTree, nextWriter, nextAt, nextFind, _, nextShape⟩
  change replaceBlock t.blocks p.location.1 (tree.map f) p.location.1 = some nextTree at nextAt
  cases Option.some.inj (nextAt.symm.trans after)
  cases Option.some.inj (nextFind.symm.trans writerAfter)
  have stillReserved := reserved_at (List.mem_of_find?_eq_some writerAfter) nextShape
  rw [conflicted] at stillReserved
  cases stillReserved

private theorem updating_unconflicted_stable {rel : Relation} {live : Bool} {entry : LazyPermission}
    (allowed : UpdatingEntry rel live entry ⟨.initialized, .reserved false⟩)
    (fixed : applyAccessPerm .read rel live entry = some entry) :
    applyAccessPerm .read rel live ⟨.initialized, .reserved false⟩ =
      some ⟨.initialized, .reserved false⟩ := by
  cases allowed with
  | stable same => exact read_entry same fixed

theorem updating_read_excludes_reserved {t : Sparse.State} {p : Sparse.Place} {next : Sparse.Blocks}
    {st tt : Sparse.Tree} {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (targetAt : t.blocks p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual t.calls .forwards st tt)
    (sourceStable : Materialized p t.calls st) (entries : UpdatingEntries p t.calls st tt)
    (read : t.blocks.read t.calls p = some next) (inside : loc ∈ p.locations)
    (different : tag ≠ p.tag) (wf : Source.StateWF t)
    (old : TagView.Mixed.ReservedControl t loc tag value) : False := by
  obtain ⟨off, covered, rfl⟩ := List.mem_map.mp inside
  obtain ⟨tree, found, present, _, reads⟩ := read_selected_map read
  rw [targetAt] at found
  cases Option.some.inj found
  obtain ⟨_, oldTree, writer, located, writerAt, live, shape⟩ := old
  cases Option.some.inj (located.symm.trans targetAt)
  have member := List.mem_of_find?_eq_some writerAt
  have named : writer.info.tag = tag := by simpa using List.find?_some writerAt
  have foreign := reserved_read_is_foreign targetAt wf covered present reads shape (named ▸ different)
  have keys := metadata related
  have paths : Sparse.tagPath (st.map Sparse.Item.info) p.tag =
      Sparse.tagPath (tt.map Sparse.Item.info) p.tag := by
    rw [(tag_queries p.tag (st.map Sparse.Item.info)).2,
      (tag_queries p.tag (tt.map Sparse.Item.info)).2, keys]
  obtain ⟨a, ha, path, protector⟩ := target_item keys member
  obtain ⟨oldPerm, explicit, admitted⟩ := entries a ha writer member path off covered
  have oldEff : writer.effective off = oldPerm := by simp [Sparse.Item.effective, explicit]
  rw [← oldEff, reserved_at member shape, path, paths, protector] at admitted
  have fixed := source_fixed_at sourceStable ha covered
  unfold Sparse.Item.readAt at fixed
  rw [path, paths, protector] at fixed
  have stable := updating_unconflicted_stable admitted fixed
  simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign, live] at stable

theorem public_read_excludes_private_kinds {reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop}
    {maps : Maps} {t : Sparse.State} {p : Sparse.Place}
    {next : Sparse.Blocks} {selected : Sparse.Tree} {loc : Location}
    {tag : Sparse.NumericTag} {kind : TagView.Kind} {value : Sparse.Scalar}
    (targetAt : t.blocks p.location.1 = some selected)
    (children : ∀ item ∈ selected, ProtectedWrite.HasImmediateChildren (selected.map (·.info.path)) item.info.path)
    (read : t.blocks.read t.calls p = some next) (publicTag : get? maps.tags p.tag = some .publicTag)
    (views : TagView.Mixed.Projects maps.tags maps.target t reservedAt)
    (inside : loc ∈ p.locations) (kindAt : get? maps.tags tag = some kind)
    (byteAt : TagView.viewByte maps.target tag loc = some value) :
    kind ≠ .localTag ∧ kind ≠ .active := by
  obtain ⟨tree, found, present, _, reads⟩ := read_selected_map read
  rw [targetAt] at found
  cases Option.some.inj found
  obtain ⟨off, member, rfl⟩ := List.mem_map.mp inside
  have held := views.control kindAt byteAt
  constructor
  · intro localKind
    subst kind
    obtain ⟨_, item, itemAt, sameTag, _, _⟩ := held
    rw [targetAt] at itemAt
    cases Option.some.inj itemAt
    obtain ⟨accessed, mem, tagAt, _⟩ := accessed_item present
    have one : accessed = item := List.mem_singleton.mp mem
    have same : tag = p.tag := by simpa only [one, sameTag] using tagAt
    rw [same, publicTag] at kindAt
    cases kindAt
  · intro activeKind
    subst kind
    have same := active_view_unread (loc := (p.location.1, off)) ⟨rfl, member⟩ targetAt present children reads held
    rw [same, publicTag] at kindAt
    cases kindAt

theorem public_range_of_read {reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop}
    {maps : Maps} {t s : Sparse.State} {p : Sparse.Place}
    {selected : Sparse.Tree} {next : Sparse.Blocks}
    (targetAt : t.blocks p.location.1 = some selected)
    (children : ∀ item ∈ selected, ProtectedWrite.HasImmediateChildren (selected.map (·.info.path)) item.info.path)
    (read : t.blocks.read t.calls p = some next) (publicTag : get? maps.tags p.tag = some .publicTag)
    (views : TagView.Mixed.Projects maps.tags maps.target t reservedAt) : PublicRange maps s p := by
  intro loc inside privateAt
  rcases privateAt with ⟨tag, kindAt, present⟩ | ⟨_, _, _, ⟨tag, _, kindAt, present⟩, _, _⟩
  · obtain ⟨value, byteAt⟩ := Option.isSome_iff_exists.mp present
    exact (public_read_excludes_private_kinds targetAt children read publicTag views inside kindAt byteAt).1 rfl
  · obtain ⟨value, byteAt⟩ := Option.isSome_iff_exists.mp present
    exact (public_read_excludes_private_kinds targetAt children read publicTag views inside kindAt byteAt).2 rfl

theorem read_live_views {maps : Maps} {t s : Sparse.State} {p : Sparse.Place}
    {tree : Sparse.Tree} {blocks : Sparse.Blocks}
    (targetAt : t.blocks p.location.1 = some tree) (wf : Source.StateWF t)
    (read : t.blocks.read t.calls p = some blocks) (publicTag : get? maps.tags p.tag = some .publicTag)
    (old : TagView.Mixed.Interpretation maps.tags maps.target maps.source t s ReadReservedControl) :
    TagView.Mixed.Interpretation maps.tags maps.target maps.source { t with blocks } s ReadReservedControl := by
  refine ⟨old.fresh, ⟨old.target.kind, old.target.oneBlock, ?_⟩, old.source, old.domains⟩
  intro tag loc value kind kindAt byteAt
  have held := old.target.control kindAt byteAt
  by_cases inside : loc ∈ p.locations
  · have children item (_ : item ∈ tree) := Example18.immediate_children wf targetAt item.info.path
    obtain ⟨nonlocal, nonactive⟩ :=
      public_read_excludes_private_kinds targetAt children read publicTag old.target inside kindAt byteAt
    cases kind with
    | localTag => exact (nonlocal rfl).elim
    | active => exact (nonactive rfl).elim
    | reserved => exact read_reserved_inside read inside wf held
    | publicTag =>
      exact read_public_inside read inside
        (fun _ found item mem => Source.effective_wf (wf.items _ _ found item mem) _) held
  · have mapped := read_outside read inside
    cases kind with
    | localTag => exact read_tag_location (kind := .localTag) held mapped
    | active => exact read_tag_location (kind := .active) held mapped
    | publicTag => exact read_tag_location (kind := .publicTag) held mapped
    | reserved => exact read_reserved_outside held mapped

private theorem public_view_control_of_read {maps : Maps} {t : Sparse.State} {p : Sparse.Place}
    {selected : Sparse.Tree} {next : Sparse.Blocks}
    (targetAt : t.blocks p.location.1 = some selected)
    (children : ∀ item ∈ selected, ProtectedWrite.HasImmediateChildren (selected.map (·.info.path)) item.info.path)
    (read : t.blocks.read t.calls p = some next) (publicTag : get? maps.tags p.tag = some .publicTag)
    (views : TagView.Mixed.Projects maps.tags maps.target t)
    (support : ReadViewSupport maps t p) : ReadPublicControl maps t p := by
  constructor
  intro tag loc value kind tagAt byteAt inside
  obtain ⟨nonlocal, nonactive⟩ :=
    public_read_excludes_private_kinds targetAt children read publicTag views inside tagAt byteAt
  refine ⟨?_, support.initialized byteAt inside⟩
  cases kind with
  | localTag => exact (nonlocal rfl).elim
  | active => exact (nonactive rfl).elim
  | reserved => rw [support.reserved tagAt inside] at byteAt; contradiction
  | publicTag => rfl

private theorem range_frame_of_block {maps : Maps} {p : Sparse.Place}
    (frame : ReadFrame maps p.location.1) : ReadRangeFrame maps p := by
  have block {loc : Location} (inside : loc ∈ p.locations) : loc.1 = p.location.1 := by
    obtain ⟨off, _, rfl⟩ := List.mem_map.mp inside
    rfl
  exact ⟨fun tag loc mem => frame.views tag loc (block mem),
    fun c t l mem => frame.calls c t l (block mem)⟩

private theorem read_blocks_relation {t s : Sparse.State} {p : Sparse.Place}
    {sourceTree updated : Sparse.Tree} (sourceAt : s.blocks p.location.1 = some sourceTree)
    (relation : ProtectorEnd.BlockEqual s.calls (some sourceTree) (some updated))
    (old : ProtectorEnd.BlocksEqual s.calls s.blocks t.blocks) :
    ProtectorEnd.BlocksEqual s.calls s.blocks (replaceBlock t.blocks p.location.1 updated) := by
  intro block
  by_cases same : block = p.location.1
  · subst block
    simpa only [replaceBlock, ite_true, sourceAt] using relation
  · simpa only [replaceBlock, same, ite_false] using old block

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
local bi (IProp GF)

theorem read_range {tags publicCalls : GName} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {locs : List Location} {vt : Sparse.Value}
    (publicAt : ∀ loc ∈ locs, ¬ view.privateAt owners loc)
    (read : locs.mapM t.heap = some vt) :
    PublicHeap.Related (GF := GF) tags publicCalls view owners t s ⊢
      ∃ vs : Sparse.Value, ⌜locs.mapM s.heap = some vs⌝ ∗ Results tags publicCalls vt vs := by
  induction locs generalizing vt with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at read
    subst vt
    iintro _
    iexists []
    iunfold Results
    isplit
    · exact pure_intro rfl
    · itrivial
  | cons loc rest ih =>
    cases atTarget : t.heap loc with
    | none => simp [List.mapM_cons, atTarget] at read
    | some byte =>
      cases atRest : rest.mapM t.heap with
      | none => simp [List.mapM_cons, atTarget, atRest] at read
      | some tail =>
        simp [List.mapM_cons, atTarget, atRest] at read
        subst vt
        iintro #heap
        ihave #atByte := (PublicHeap.at_public (GF := GF) (tags := tags) (publicCalls := publicCalls)
          (s := s) (view := view) (owners := owners) (by simp [atTarget])
          (publicAt loc List.mem_cons_self)) $$ heap
        ihave ⟨%actual, %sourceAt, #related⟩ := PublicScalar.read_at atTarget $$ atByte
        ihave ⟨%suffix, %sourceRest, restRelated⟩ := ih
          (fun loc mem => publicAt loc (List.mem_cons_of_mem _ mem)) atRest $$ heap
        iexists actual :: suffix
        iunfold Results
        iframe related restRelated
        exact pure_intro (by simp [List.mapM_cons, sourceAt.1, sourceRest])

variable [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF]

theorem match_copy (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p : Sparse.Place} {tree : Sparse.Tree} {vt : Sparse.Value}
    (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : t.copy p = some (vt, next)) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame -∗
      ∃ vs : Sparse.Value,
        ⌜s.copy p = some (vs, s) ∧ next = t⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  obtain ⟨scan, newBlocks, read, rfl⟩ := (Sparse.State.copy_positive_iff _ _ _ _ positive).mp actual
  have present := tag_present found read
  have targetRead := read_blocks found present stable
  cases (read.symm.trans targetRead : some newBlocks = some t.blocks)
  simp only [WithPublicHeap, Interp, World]
  iintro ⟨⟨⟨#programs, ⟨%state, calls, views⟩, publicCalls, taint⟩, #heap⟩, frame⟩
  ihave ⟨%vs, %scanSource, results⟩ := read_range (GF := GF)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls) publicAt scan $$ heap
  have sourceRead := read_blocks common present (state.calls.symm ▸ stable)
  have sourceCopy : s.copy p = some (vs, s) :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mpr ⟨scanSource, s.blocks, sourceRead, rfl⟩
  iexists vs
  iframe programs %state calls views publicCalls taint heap results frame
  exact pure_intro ⟨sourceCopy, trivial⟩

theorem match_primitive (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p : Sparse.Place} {tree : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : Source.PrimStep ht (.copy (.place p)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) s []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  obtain ⟨vt, physical, rfl, rfl⟩ := (Source.prim_step_copy_iff boundT _ _ _ _ _).mp actual
  iintro H
  ihave ⟨%vs, %matched, world, results, frame⟩ :=
    match_copy names positive found common stable publicAt physical frame $$ H
  have source := (Source.prim_step_copy_iff boundS p s s (.val vs) []).mpr ⟨vs, matched.1, rfl, rfl⟩
  iexists vt, vs
  iframe world results frame
  exact pure_intro ⟨rfl, rfl, matched.2, source⟩

theorem match_pointer (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {tree : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) s []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  iintro ⟨world, #pointer, frame⟩
  ihave ⟨%same, _⟩ := PublicScalar.pointer_source $$ pointer
  have samePlace : q = p := by
    cases p
    cases q
    cases same
    cases size
    rfl
  subst q
  iapply (match_primitive names boundT boundS positive found common stable publicAt actual frame) $$
    [$world $frame]

/-- The source premise is reducibility at the actual copy redex. It is
independent of the target successor. -/
theorem match_directional (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : ReadEntries p s.calls st tt)
    (publicAt : PublicRange maps s p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  simp only [WithPublicHeap, Interp, World]
  iintro ⟨⟨⟨#programs, ⟨%state, calls, views⟩, publicCalls, taint⟩, #heap⟩, #pointer, frame⟩
  ihave ⟨%same, _⟩ := PublicScalar.pointer_source $$ pointer
  have samePlace : q = p := by
    cases p
    cases q
    cases same
    cases size
    rfl
  subst q
  obtain ⟨outS, back, spawnedS, sourceStep⟩ := safe
  obtain ⟨vs, sourceCopy, rfl, rfl⟩ :=
    (Source.prim_step_copy_iff boundS _ _ _ outS spawnedS).mp sourceStep
  obtain ⟨vt, targetCopy, rfl, rfl⟩ := (Source.prim_step_copy_iff boundT _ _ _ out spawned).mp actual
  obtain ⟨scanS, sb, borrowS, backEq⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mp sourceCopy
  obtain ⟨scanT, tb, borrowT, nextEq⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mp targetCopy
  have trees : ProtectedWrite.SparseTreeEqual s.calls .forwards st tt := by
    simpa only [sourceAt, targetAt, ProtectorEnd.BlockEqual] using state.blocks p.location.1
  obtain ⟨rfl, targetBorrow⟩ :=
    read_transfer state.calls sourceAt targetAt trees sourceStable entries borrowS
  cases (Option.some.inj (borrowT.symm.trans targetBorrow))
  have backEq' : back = s := backEq
  have nextEq' : next = t := nextEq
  subst back next
  ihave ⟨%other, %scan, results⟩ := read_range (GF := GF)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls) publicAt scanT $$ heap
  cases Option.some.inj (scan.symm.trans scanS)
  iexists vt, vs, s
  iframe programs %state calls views publicCalls taint heap results frame
  exact pure_intro ⟨rfl, rfl, rfl, rfl, sourceStep⟩

private theorem match_freezing_core (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    {allowConflict : Bool} {reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop}
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt allowConflict)
    (restoreViews : ∀ {blocks : Sparse.Blocks}, t.blocks.read t.calls p = some blocks →
      get? maps.tags p.tag = some .publicTag →
      TagView.Mixed.Interpretation maps.tags maps.target maps.source t s reservedAt →
      ProtectedWrite.SparseTreeEqual s.calls .forwards st tt → s.calls = t.calls →
      PublicRange maps s p ∧
        TagView.Mixed.Interpretation maps.tags maps.target maps.source { t with blocks } s reservedAt)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s reservedAt ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back reservedAt ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  simp only [WithPublicHeap, Interp, World, CallResource.World, TagView.Mixed.Views]
  iintro ⟨⟨⟨#programs, ⟨%state, ⟨%calls, callAuth⟩, ⟨%views, tagAuth, targetAuth, sourceAuth⟩⟩,
    publicCalls, taint⟩, #heap⟩, #pointer, frame⟩
  ihave ⟨%same, #root⟩ := PublicScalar.pointer_source $$ pointer
  have samePlace : q = p := by
    cases p
    cases q
    cases same
    cases size
    rfl
  subst q
  ihave ⟨%publicTag, tagAuth, _⟩ := TagView.lookup $$ [$tagAuth $root]
  obtain ⟨outS, back, spawnedS, sourceStep⟩ := safe
  obtain ⟨vs, sourceCopy, rfl, rfl⟩ :=
    (Source.prim_step_copy_iff boundS _ _ _ outS spawnedS).mp sourceStep
  obtain ⟨vt, targetCopy, rfl, rfl⟩ := (Source.prim_step_copy_iff boundT _ _ _ out spawned).mp actual
  obtain ⟨scanS, sb, borrowS, backEq⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mp sourceCopy
  obtain ⟨scanT, tb, borrowT, rfl⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mp targetCopy
  have trees : ProtectedWrite.SparseTreeEqual s.calls .forwards st tt := by
    simpa only [sourceAt, targetAt, ProtectorEnd.BlockEqual] using state.blocks p.location.1
  obtain ⟨publicAt, views'⟩ := restoreViews borrowT publicTag views trees state.calls
  obtain ⟨rfl, updated, targetBorrow, directional⟩ :=
    read_freezing_transfer state.calls sourceAt targetAt trees sourceStable entries borrowS
  cases Option.some.inj (borrowT.symm.trans targetBorrow)
  have backEq' : back = s := backEq
  subst back
  let t' : Sparse.State := { t with blocks := replaceBlock t.blocks p.location.1 updated }
  have state' : StateRel scalar (heapletProjection s.blocks.layout maps.tags maps.target)
      (callProjection s.blocks.layout maps.calls) t' s :=
    { state with blocks := read_blocks_relation sourceAt directional state.blocks }
  have calls' : CallResource.Interprets maps.calls t' ∧ CallResource.Interprets maps.calls s :=
    ⟨read_calls targetBorrow calls.1, calls.2⟩
  have targetPublic : CallResource.Public.Preserves t t' := ⟨Nat.le_refl _, Or.inr⟩
  have sourcePublic : CallResource.Public.Preserves s s := ⟨Nat.le_refl _, Or.inr⟩
  ihave publicCalls := CallResource.Public.preserve targetPublic sourcePublic $$ publicCalls
  ihave ⟨%other, %scan, results⟩ := read_range (GF := GF)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls) publicAt scanT $$ heap
  cases Option.some.inj (scan.symm.trans scanS)
  have restoreHeap : PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
      (heapletProjection s.blocks.layout maps.tags maps.target)
      (callProjection s.blocks.layout maps.calls) t s ⊢
    PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
      (heapletProjection s.blocks.layout maps.tags maps.target)
      (callProjection s.blocks.layout maps.calls) t' s := by
    simp only [PublicHeap.Related, PublicScalar.At, t']
    exact .rfl
  ihave #heap' := restoreHeap $$ heap
  isimp only [t'] at heap' publicCalls
  dsimp only [t'] at state' calls'
  iexists vt, vs, s
  iframe programs %state' %calls' %views' callAuth tagAuth targetAuth sourceAuth publicCalls taint heap' results frame
  exact pure_intro ⟨rfl, rfl, rfl, sourceStep⟩

theorem match_freezing_control (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (publicAt : PublicRange maps s p) (control : ReadPublicControl maps t p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  match_freezing_core names boundT boundS size positive sourceAt targetAt sourceStable entries
    (fun read _ views _ _ => ⟨publicAt, read_views control read views⟩) safe actual frame

theorem match_freezing_public (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (children : ∀ item ∈ tt, ProtectedWrite.HasImmediateChildren (tt.map (·.info.path)) item.info.path)
    (support : ReadViewSupport maps t p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  match_freezing_core names boundT boundS size positive sourceAt targetAt sourceStable entries
    (fun read tag views _ _ => ⟨public_range_of_read targetAt children read tag views.target,
      read_views (public_view_control_of_read targetAt children read tag views.target support) read views⟩) safe actual frame

theorem match_freezing_public_wf (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  obtain ⟨_, copy, _, _⟩ := (Source.prim_step_copy_iff boundT _ _ _ _ _).mp actual
  have nextWF := Source.copy_preserves_wf targetWF copy
  have children item (_ : item ∈ tt) := Example18.immediate_children targetWF targetAt item.info.path
  iintro input
  ihave ⟨%vt, %vs, %back, %matched, world, results, framed⟩ :=
    match_freezing_core names boundT boundS size positive sourceAt targetAt sourceStable entries
      (fun read publicTag views related callsEq => by
        refine ⟨public_range_of_read targetAt children read publicTag views.target,
          read_views (public_view_control_of_read targetAt children read publicTag views.target ?_) read views⟩
        refine ⟨?_, fun _ _ _ found item mem => Source.effective_wf (targetWF.items _ _ found item mem) _⟩
        intro tag loc kindAt inside
        cases found : TagView.viewByte maps.target tag loc with
        | none => rfl
        | some value =>
          have distinct : tag ≠ p.tag := by
            intro eq
            rw [eq, publicTag] at kindAt
            cases kindAt
          have held := views.target.control kindAt found
          rw [callsEq] at related sourceStable entries
          exact (updating_read_excludes_reserved targetAt related sourceStable entries read inside
            distinct targetWF held).elim)
      safe actual frame $$ input
  obtain ⟨outEq, noSpawn, backEq, sourceStep⟩ := matched
  subst back
  iexists vt, vs, s
  iframe world results framed
  exact pure_intro ⟨outEq, noSpawn, rfl, sourceStep, nextWF, sourceWF⟩

theorem match_public_read_wf (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt true)
    (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  obtain ⟨_, copy, _, _⟩ := (Source.prim_step_copy_iff boundT _ _ _ _ _).mp actual
  have nextWF := Source.copy_preserves_wf targetWF copy
  have children item (_ : item ∈ tt) := Example18.immediate_children targetWF targetAt item.info.path
  simp only [WithReadPublicHeap]
  iintro input
  ihave ⟨%vt, %vs, %back, %matched, world, results, framed⟩ :=
    match_freezing_core names (reservedAt := ReadReservedControl) boundT boundS size positive sourceAt
      targetAt sourceStable entries
      (fun read publicTag views _ _ => ⟨public_range_of_read targetAt children read publicTag views.target,
        read_live_views targetAt targetWF read publicTag views⟩) safe actual frame $$ input
  obtain ⟨outEq, noSpawn, backEq, sourceStep⟩ := matched
  subst back
  iexists vt, vs, s
  iframe world results framed
  exact pure_intro ⟨outEq, noSpawn, rfl, sourceStep, nextWF, sourceWF⟩

theorem match_public_read_preserved_wf (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size)
    (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  simp only [WithReadPublicHeap, WithPublicHeap, Interp, World, CallResource.World, TagView.Mixed.Views]
  iintro ⟨⟨⟨#programs, ⟨%state, ⟨%calls, callAuth⟩, ⟨%views, tagAuth, targetAuth, sourceAuth⟩⟩,
    publicCalls, taint⟩, #heap⟩, #pointer, frame⟩
  ihave ⟨%same, #root⟩ := PublicScalar.pointer_source $$ pointer
  have samePlace : q = p := by
    cases p
    cases q
    cases same
    cases size
    rfl
  subst q
  obtain ⟨outS, back, spawnedS, sourceStep⟩ := safe
  obtain ⟨vs, sourceCopy, rfl, rfl⟩ :=
    (Source.prim_step_copy_iff boundS _ _ _ _ _).mp sourceStep
  obtain ⟨vt, targetCopy, rfl, rfl⟩ :=
    (Source.prim_step_copy_iff boundT _ _ _ _ _).mp actual
  by_cases zero : p.size = 0
  · rw [Sparse.State.copy_zero _ _ zero] at sourceCopy targetCopy
    cases Option.some.inj sourceCopy
    cases Option.some.inj targetCopy
    iexists [], [], s
    iframe programs %state %calls callAuth %views tagAuth targetAuth sourceAuth publicCalls taint heap frame
    isplit
    · exact pure_intro ⟨rfl, rfl, sourceStep, targetWF, sourceWF⟩
    · simp only [Results]
      itrivial
  have nextWF := Source.copy_preserves_wf targetWF targetCopy
  have backWF := Source.copy_preserves_wf sourceWF sourceCopy
  obtain ⟨scanS, sb, borrowS, rfl⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ zero).mp sourceCopy
  obtain ⟨scanT, tb, borrowT, rfl⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ zero).mp targetCopy
  have oldCalls := state.calls
  have related := read_blocks_preserve_relation state.blocks borrowS
    (by rw [oldCalls]; exact borrowT)
  obtain ⟨st, sourceAt, _, _⟩ := read_selected_map borrowS
  obtain ⟨tt, targetAt, _, _⟩ := read_selected_map borrowT
  ihave ⟨%publicTag, tagAuth, _⟩ := TagView.lookup $$ [$tagAuth $root]
  have children item (_ : item ∈ tt) := Example18.immediate_children targetWF targetAt item.info.path
  have publicAt : PublicRange maps s p := public_range_of_read targetAt children borrowT publicTag views.target
  have sourceLayout := Sparse.Blocks.read_preserves_layout _ _ _ _ borrowS
  have state' : StateRel scalar (heapletProjection sb.layout maps.tags maps.target)
      (callProjection sb.layout maps.calls) { t with blocks := tb } { s with blocks := sb } := by
    rw [sourceLayout]
    exact { state with blocks := related }
  have viewsT := read_live_views targetAt targetWF borrowT publicTag views
  have swapped : TagView.Mixed.Interpretation maps.tags maps.source maps.target
      s { t with blocks := tb } ReadReservedControl :=
    ⟨fun tagAt => (viewsT.fresh tagAt).symm, viewsT.source, viewsT.target, fun a b => (viewsT.domains a b).symm⟩
  have viewsS := read_live_views (maps := { maps with target := maps.source, source := maps.target })
    sourceAt sourceWF borrowS publicTag swapped
  have views' : TagView.Mixed.Interpretation maps.tags maps.target maps.source
      { t with blocks := tb } { s with blocks := sb } ReadReservedControl :=
    ⟨fun tagAt => (viewsS.fresh tagAt).symm, viewsS.source, viewsS.target, fun a b => (viewsS.domains a b).symm⟩
  have calls' : CallResource.Interprets maps.calls { t with blocks := tb } ∧
      CallResource.Interprets maps.calls { s with blocks := sb } :=
    ⟨read_calls borrowT calls.1, read_calls borrowS calls.2⟩
  ihave publicCalls := CallResource.Public.preserve (⟨Nat.le_refl _, Or.inr⟩ :
    CallResource.Public.Preserves t { t with blocks := tb })
    (⟨Nat.le_refl _, Or.inr⟩ : CallResource.Public.Preserves s { s with blocks := sb }) $$ publicCalls
  have run : Source.CopyBindHead (.copy (.place p)) s (.val vs) { s with blocks := sb } [] :=
    .copyPositive zero ((Source.read_mem_locations _ _).trans scanS) borrowS
  ihave taint := Taint.transport_at (.copy run) $$ taint
  ihave ⟨%other, %scan, results⟩ := read_range (GF := GF)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls) publicAt scanT $$ heap
  cases Option.some.inj (scan.symm.trans scanS)
  have restoreHeap : PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
      (heapletProjection s.blocks.layout maps.tags maps.target)
      (callProjection s.blocks.layout maps.calls) t s ⊢
    PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
      (heapletProjection sb.layout maps.tags maps.target)
      (callProjection sb.layout maps.calls) { t with blocks := tb } { s with blocks := sb } := by
    rw [sourceLayout]
    simp only [PublicHeap.Related, PublicScalar.At]
    exact .rfl
  ihave #heap' := restoreHeap $$ heap
  iexists vt, vs, { s with blocks := sb }
  iframe programs %state' %calls' callAuth %views' tagAuth targetAuth sourceAuth publicCalls taint heap' results frame
  exact pure_intro ⟨rfl, rfl, sourceStep, nextWF, backWF⟩

theorem public_copy_reducible (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State} {p q : Sparse.Place}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (targetWF : Source.StateWF t)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ next : Sparse.State,
        ⌜Source.PrimStep ht (.copy (.place q)) t (.val vt) next []⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
        PublicScalar.Related names.borrow.tags names.publicCalls
          (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame := by
  simp only [WithReadPublicHeap, WithPublicHeap, Interp, World]
  iintro ⟨⟨⟨#programs, ⟨%state, calls, views⟩, publicCalls, taint⟩, #heap⟩, #pointer, frame⟩
  ihave ⟨%same, _⟩ := PublicScalar.pointer_source $$ pointer
  have samePlace : q = p := by
    cases p
    cases q
    cases same
    cases size
    rfl
  subst q
  obtain ⟨outS, back, spawnedS, sourceStep⟩ := safe
  obtain ⟨vs, sourceCopy, _, _⟩ := (Source.prim_step_copy_iff boundS _ _ _ _ _).mp sourceStep
  obtain ⟨vt, next, targetCopy⟩ := copy_exists state targetWF sourceCopy
  have targetStep := (Source.prim_step_copy_iff boundT p t next (.val vt) []).mpr
    ⟨vt, targetCopy, rfl, rfl⟩
  iexists vt, next
  iframe programs %state calls views publicCalls taint heap pointer frame
  exact pure_intro targetStep

theorem match_public_read_from_source (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State} {p q : Sparse.Place}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ next : Sparse.State, ∃ back : Sparse.State,
        ⌜Source.PrimStep ht (.copy (.place q)) t (.val vt) next [] ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  iintro input
  ihave ⟨%vt, %next, %targetStep, input⟩ :=
    public_copy_reducible names boundT boundS size targetWF safe frame $$ input
  ihave ⟨%result, %vs, %back, %matched, world, results, framed⟩ :=
    match_public_read_preserved_wf names boundT boundS size targetWF sourceWF safe targetStep frame $$ input
  obtain ⟨same, _, sourceStep, nextWF, backWF⟩ := matched
  cases same
  iexists vt, vs, next, back
  iframe world results framed
  exact pure_intro ⟨targetStep, sourceStep, nextWF, backWF⟩

theorem match_freezing_range (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (publicAt : PublicRange maps s p) (disjoint : ReadRangeFrame maps p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  match_freezing_control names boundT boundS size positive sourceAt targetAt sourceStable entries publicAt
    (public_control_of_range disjoint) safe actual frame

theorem match_freezing (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (publicAt : PublicRange maps s p) (disjoint : ReadFrame maps p.location.1)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  match_freezing_range names boundT boundS size positive sourceAt targetAt sourceStable entries publicAt
    (range_frame_of_block disjoint) safe actual frame

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
