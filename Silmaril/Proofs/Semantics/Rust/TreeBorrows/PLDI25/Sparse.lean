module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sequential.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse

private theorem mapM_isSome_iff {α β : Type} (xs : List α) (f : α → Option β) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp [pure]
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, bind, hx]
    | some value =>
      have hb : ((xs.mapM f).bind fun vs => some (value :: vs)).isSome =
          (xs.mapM f).isSome := by cases xs.mapM f <;> rfl
      simpa [List.mapM_cons, bind, pure, hx, hb] using ih

private theorem mapM_map_result {α β γ : Type} (xs : List α) (f : α → Option β)
    (g : β → γ) : (xs.mapM f).map (List.map g) = xs.mapM (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    cases f x with
    | none => simp [bind]
    | some value =>
      simp only [bind, Option.bind_some, Option.map_some]
      rw [← ih]
      cases xs.mapM f <;> rfl

private theorem mapM_congr {α β : Type} (xs : List α) {f g : α → Option β}
    (eq : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, eq x (by simp),
      ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))]

private theorem path_last (infos : List Sparse.ItemInfo) (tag : Nat) :
    (Sparse.tagPath infos tag).getLast? = some tag := by
  unfold Sparse.tagPath
  cases found : infos.find? (fun info => info.tag == tag) with
  | none => rfl
  | some info =>
    have h := List.find?_some found
    simp_all [Sparse.ItemInfo.path]

private theorem contains_tag (items : Sparse.Tree) (tag : Nat) (off : Int) :
    Tree.containsTag (items.map (Sparse.Item.project off)) (Sparse.tagPath (items.map Sparse.Item.info) tag) =
      (items.map Sparse.Item.info).any (fun info => info.tag == tag) := by
  unfold Tree.containsTag
  rw [List.any_map]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro found
    obtain ⟨item, hin, heq⟩ := List.any_eq_true.mp found
    have h := congrArg List.getLast? (beq_iff_eq.mp heq)
    rw [path_last] at h
    have htag : item.info.tag = tag := by simpa [Sparse.Item.project, Sparse.ItemInfo.path] using h
    exact List.any_eq_true.mpr ⟨item.info, List.mem_map_of_mem hin, by simp [htag]⟩
  · intro found
    cases h : (items.map Sparse.Item.info).find? (fun info => info.tag == tag) with
    | none =>
      obtain ⟨info, hin, ok⟩ := List.any_eq_true.mp found
      exact (List.find?_eq_none.mp h info hin ok).elim
    | some info =>
      obtain ⟨item, hin, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
      exact List.any_eq_true.mpr ⟨item, hin, by simp [Sparse.tagPath, Sparse.Item.project, h]⟩

private theorem item_read_info (item next : Sparse.Item) (calls : List CallId) (via : Tag)
    (offsets : List Int) (h : item.read calls via offsets = some next) :
    next.info = item.info := by
  unfold Sparse.Item.read at h
  split at h <;> cases h
  rfl

private theorem item_read_projection (item next : Sparse.Item) (calls : List CallId)
    (via : Tag) (offsets : List Int) (off : Int) (h : item.read calls via offsets = some next) :
    some (next.project off) = if off ∈ offsets then (item.project off).applyAccess calls via .read
      else some (item.project off) := by
  unfold Sparse.Item.read at h
  split at h
  · rename_i ok
    cases h
    by_cases inside : off ∈ offsets
    · have hs := List.all_eq_true.mp ok off inside
      change some _ = if off ∈ offsets then
        (item.readAt calls via off).map (fun perm => { item.project off with perm })
        else some (item.project off)
      cases step : item.readAt calls via off with
      | none => simp [step] at hs
      | some perm => simp [inside, step, Sparse.Item.project, Sparse.Item.effective]
    · simp [inside, Sparse.Item.project, Sparse.Item.effective]
  · cases h

private theorem tree_read_layout (items next : Sparse.Tree) (calls : List CallId) (via : Tag)
    (offsets : List Int) (h : items.mapM (fun (item : Sparse.Item) => item.read calls via offsets) = some next) :
    next.map Sparse.Item.info = items.map Sparse.Item.info := by
  induction items generalizing next with
  | nil => simpa [pure] using h
  | cons item rest ih =>
    cases head : item.read calls via offsets with
    | none => simp [List.mapM_cons, bind, head] at h
    | some first =>
      cases tail : rest.mapM (fun (item : Sparse.Item) => item.read calls via offsets) with
      | none => simp [List.mapM_cons, bind, head, tail] at h
      | some more =>
        simp [List.mapM_cons, bind, pure, head, tail] at h
        subst next
        simp [item_read_info _ _ _ _ _ head, ih _ tail]

private theorem tree_read_isSome (items : Sparse.Tree) (calls : List CallId) (via : Tag)
    (offsets : List Int) :
    (items.mapM (fun (item : Sparse.Item) => item.read calls via offsets)).isSome = true ↔
      ∀ off ∈ offsets,
        (((items.map (Sparse.Item.project off)).mapM
          (fun node => node.applyAccess calls via .read)) : Option Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Tree).isSome = true := by
  have item_ok (item : Sparse.Item) :
      (item.read calls via offsets).isSome = true ↔
        ∀ off ∈ offsets, (item.readAt calls via off).isSome = true := by
    simp [Sparse.Item.read, apply_ite, List.all_eq_true]
  rw [mapM_isSome_iff]
  constructor
  · intro h off hin
    rw [List.mapM_map, mapM_isSome_iff]
    intro item mem
    simpa [Sparse.Item.project, Sparse.Item.readAt, Node.applyAccess] using
      (item_ok item).mp (h item mem) off hin
  · intro h item mem
    apply (item_ok item).mpr
    intro off hin
    have atOff := h off hin
    rw [List.mapM_map, mapM_isSome_iff] at atOff
    simpa [Sparse.Item.project, Sparse.Item.readAt, Node.applyAccess] using atOff item mem

private theorem tree_read_at (items next : Sparse.Tree) (calls : List CallId) (via : Tag)
    (offsets : List Int) (off : Int)
    (h : items.mapM (fun (item : Sparse.Item) => item.read calls via offsets) = some next) :
    some (next.map (Sparse.Item.project off)) =
      if off ∈ offsets then (items.map (Sparse.Item.project off)).mapM
        (fun node => node.applyAccess calls via .read) else some (items.map (Sparse.Item.project off)) := by
  have result := mapM_map_result items (fun (item : Sparse.Item) => item.read calls via offsets) (Sparse.Item.project off)
  rw [h] at result
  have eq : ∀ item ∈ items,
      (item.read calls via offsets).map (Sparse.Item.project off) =
        if off ∈ offsets then (item.project off).applyAccess calls via .read
        else some (item.project off) := by
    intro item mem
    have ok := mapM_isSome_iff items (fun (item : Sparse.Item) => item.read calls via offsets) |>.mp
      (by simp [h]) item mem
    cases hh : item.read calls via offsets with
    | none => simp [hh] at ok
    | some entry => exact item_read_projection _ _ _ _ _ _ hh
  have congrMap := mapM_congr items eq
  rw [congrMap] at result
  by_cases inside : off ∈ offsets
  · simpa [inside, List.mapM_map, Function.comp_def] using result
  · simp only [Option.map_some, ite_eq_right inside] at result ⊢
    change some (next.map (Sparse.Item.project off)) =
      items.mapM (m := Option) (fun item => pure (item.project off)) at result
    rwa [List.mapM_pure] at result

private theorem project_locations (p : Sparse.Place) (layout : Sparse.Layout) :
    (p.project layout).locations = p.locations := by
  simp [Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Place.locations, Sparse.Place.project, Sparse.Place.locations, Sparse.Place.offsets]

theorem mem_offsets_iff (p : Sparse.Place) (off : Int) :
    off ∈ p.offsets ↔ p.location.2 ≤ off ∧ off < p.location.2 + (p.size : Int) := by
  simp only [Sparse.Place.offsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro ⟨lower, upper⟩
    refine ⟨(off - p.location.2).toNat, ?_, ?_⟩ <;> omega

private theorem mem_locations (p : Sparse.Place) (b : Block) (off : Int) :
    (b, off) ∈ p.locations ↔ b = p.location.1 ∧ off ∈ p.offsets := by
  simp only [Sparse.Place.locations, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, hb, rfl⟩
    exact ⟨hb.symm, hx⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨off, hx, rfl, rfl⟩

private theorem blocks_read_inv (blocks next : Sparse.Blocks) (calls : List CallId)
    (p : Sparse.Place) (h : blocks.read calls p = some next) :
    ∃ items more, blocks p.location.1 = some items ∧
      items.mapM (fun (item : Sparse.Item) =>
        item.read calls (Sparse.tagPath (items.map Sparse.Item.info) p.tag) p.offsets) = some more ∧
      next = fun b => if b = p.location.1 then some more else blocks b := by
  unfold Sparse.Blocks.read at h
  cases lookup : blocks p.location.1 with
  | none => simp [bind, lookup] at h
  | some items =>
    simp only [bind, lookup, Option.bind_some] at h
    split at h
    · cases step : items.mapM (fun item =>
        item.read calls (Sparse.tagPath (items.map Sparse.Item.info) p.tag) p.offsets) with
      | none => simp [step] at h
      | some more =>
        simp [step, pure] at h
        exact ⟨items, more, rfl, step, h.symm⟩
    · cases h

theorem blocks_read_layout (blocks next : Sparse.Blocks) (calls : List CallId)
    (p : Sparse.Place) (h : blocks.read calls p = some next) :
    next.layout = blocks.layout := by
  obtain ⟨items, more, lookup, step, rfl⟩ := blocks_read_inv _ _ _ _ h
  funext b
  by_cases hb : b = p.location.1
  · subst b
    simp [Sparse.Blocks.layout, lookup, tree_read_layout _ _ _ _ _ step]
  · simp [Sparse.Blocks.layout, hb]

theorem blocks_read_project (blocks : Sparse.Blocks) (calls : List CallId) (p : Sparse.Place)
    (positive : p.size ≠ 0) :
    (blocks.read calls p).map Sparse.Blocks.project =
      blocks.project.read calls (p.project blocks.layout) := by
  have nonempty : p.location.2 ∈ p.offsets := by
    apply List.mem_map.mpr
    exact ⟨0, List.mem_range.mpr (Nat.pos_of_ne_zero positive), by simp⟩
  have absent (off : Int) (h : blocks p.location.1 = none) :
      blocks.project.readAt calls (p.project blocks.layout).tag (p.location.1, off) = none := by
    simp [Forest.readAt, Sparse.Blocks.project, h]
  unfold Sparse.Blocks.read Forest.read
  rw [project_locations]
  cases lookup : blocks p.location.1 with
  | none =>
    have fail : ¬ p.locations.all
        (fun loc => (blocks.project.readAt calls (p.project blocks.layout).tag loc).isSome) := by
      intro h
      have ok := List.all_eq_true.mp h _ ((mem_locations p _ _).mpr ⟨rfl, nonempty⟩)
      simp [absent _ lookup] at ok
    simp [bind, fail]
  | some items =>
    let via := Sparse.tagPath (items.map Sparse.Item.info) p.tag
    have ptag : (p.project blocks.layout).tag = via := by
      simp [Sparse.Place.project, Sparse.Blocks.layout, Sparse.Layout.path, lookup, via]
    have point (off : Int) :
        blocks.project.readAt calls via (p.location.1, off) =
          if (items.map Sparse.Item.info).any (fun info => info.tag == p.tag) then
            (items.map (Sparse.Item.project off)).mapM (fun node => node.applyAccess calls via .read)
          else none := by
      simp [Forest.readAt, Sparse.Blocks.project, lookup, Tree.applyAccess, via, contains_tag]
    rw [ptag]
    simp only [bind, Option.bind_some]
    split
    · rename_i present
      have agree :
          (items.mapM (fun (item : Sparse.Item) => item.read calls via p.offsets)).isSome = true ↔
            p.locations.all (fun loc => (blocks.project.readAt calls via loc).isSome) = true := by
        rw [tree_read_isSome]
        simp [Sparse.Place.locations, List.all_map, List.all_eq_true, point, present]
      change ((items.mapM (fun (item : Sparse.Item) => item.read calls via p.offsets)).bind
          (fun next => some (fun b => if b = p.location.1 then some next else blocks b))).map
          Sparse.Blocks.project = _
      cases h : items.mapM (fun (item : Sparse.Item) => item.read calls via p.offsets) with
      | none => simp [h] at agree; simp [agree]
      | some next =>
        have ok := agree.mp (by simp [h])
        simp only [Option.bind_some, Option.map_some, ok, ↓reduceIte, Option.some.injEq]
        funext loc
        obtain ⟨b, off⟩ := loc
        simp only [mem_locations]
        by_cases hb : b = p.location.1
        · subst b
          simpa [Sparse.Blocks.project, lookup, point, present] using
            tree_read_at items next calls via p.offsets off h
        · simp [Sparse.Blocks.project, hb]
    · rename_i missing
      have fail : ¬ p.locations.all (fun loc => (blocks.project.readAt calls via loc).isSome) := by
        intro h
        have ok := List.all_eq_true.mp h _ ((mem_locations p _ _).mpr ⟨rfl, nonempty⟩)
        simp [point, missing] at ok
      simp [fail]

theorem copy_positive_iff (s next : Sparse.State) (p : Sparse.Place) (v : Sparse.Value)
    (positive : p.size ≠ 0) :
    s.copy p = some (v, next) ↔
      p.locations.mapM s.heap = some v ∧
        ∃ blocks, s.blocks.read s.calls p = some blocks ∧ next = { s with blocks } := by
  rw [Sparse.State.copy, ite_eq_right positive]
  cases heap : p.locations.mapM s.heap with
  | none => simp [bind]
  | some value =>
    cases read : s.blocks.read s.calls p with
    | none => simp [bind]
    | some blocks => simp [bind, pure, eq_comm]

theorem copy_frame (s next : Sparse.State) (p : Sparse.Place) (v : Sparse.Value)
    (h : s.copy p = some (v, next)) :
    next.heap = s.heap ∧ next.blocks.layout = s.blocks.layout ∧
      next.calls = s.calls ∧ next.nextTag = s.nextTag ∧ next.nextCall = s.nextCall := by
  by_cases zero : p.size = 0
  · simp [Sparse.State.copy, zero] at h
    simp [← h.2]
  · obtain ⟨_, blocks, read, rfl⟩ := (copy_positive_iff _ _ _ _ zero).mp h
    exact ⟨rfl, blocks_read_layout _ _ _ _ read, rfl, rfl, rfl⟩

theorem copy_project (s : Sparse.State) (p : Sparse.Place) :
    (s.copy p).map (fun (v, next) => (v.map (Sparse.Scalar.project s.blocks.layout), next.project)) =
      s.project.copy (p.project s.blocks.layout) := by
  have heap := mapM_map_result p.locations s.heap (Sparse.Scalar.project s.blocks.layout)
  have heapRead : s.project.heap.read (p.project s.blocks.layout) =
      (p.locations.mapM s.heap).map (List.map (Sparse.Scalar.project s.blocks.layout)) := by
    rw [Heap.read, project_locations, heap]
    rfl
  unfold Sparse.State.copy AddressedState.copy
  rw [heapRead]
  split
  · rename_i zero
    have empty : (p.project s.blocks.layout).locations = [] := by
      simp [Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Place.locations, Sparse.Place.project, zero]
    simp [Sparse.Place.locations, Sparse.Place.offsets, zero, Forest.read, empty, bind, pure]
  · rename_i positive
    have read := blocks_read_project s.blocks s.calls p positive
    change _ = (do
      let value ← (p.locations.mapM s.heap).map (List.map (Sparse.Scalar.project s.blocks.layout))
      let forest ← s.blocks.project.read s.calls (p.project s.blocks.layout)
      pure (value, { s.project with forest }))
    rw [← read]
    cases h : p.locations.mapM s.heap with
    | none => simp [bind]
    | some value =>
      cases step : s.blocks.read s.calls p with
      | none => simp [bind]
      | some blocks =>
        simp only [bind, Option.bind_some, Option.map_some, pure, Option.some.injEq,
          Prod.mk.injEq, true_and]
        simp [Sparse.State.project, blocks_read_layout _ _ _ _ step]

private theorem effective_valid (item : Sparse.Item) (valid : item.Valid) (off : Int) :
    (item.effective off).WellFormed := by
  cases h : item.entries off with
  | none => simpa [Sparse.Item.effective, h, LazyPermission.WellFormed] using valid.defaultValid
  | some perm => simpa [Sparse.Item.effective, h] using valid.initialized off perm h

private theorem read_perm_ne_reservedIM (old new : LazyPermission) (rel : Relation) (prot : Bool)
    (h : applyAccessPerm .read rel prot old = some new) (hne : old.permission ≠ .reservedIM) :
    new.permission ≠ .reservedIM := by
  obtain ⟨init, perm⟩ := old
  cases hl : rel.isLocal <;> cases prot <;> cases init <;> cases perm
  all_goals try (rename_i conflict; cases conflict)
  all_goals
    simp [applyAccessPerm, applyAccessPermInner, hl, afterAccessInit, bind] at h hne <;>
      cases h <;> simp

private theorem read_perm_reachable (item : Sparse.Item) (valid : item.Valid) (off : Int)
    (new : LazyPermission) (rel : Relation) (prot : Bool)
    (h : applyAccessPerm .read rel prot (item.effective off) = some new)
    (enabled : item.info.defaultPerm ≠ .disabled) :
    Sparse.permissionReaches item.info.defaultPerm new.permission := by
  have before : Sparse.permissionReaches item.info.defaultPerm (item.effective off).permission := by
    cases hEntry : item.entries off with
    | none =>
      simp only [Sparse.Item.effective, hEntry, Option.getD_none]
      cases hd : item.info.defaultPerm with
      | reserved conflicted => cases conflicted <;> simp [Sparse.permissionReaches]
      | _ => simp [Sparse.permissionReaches]
    | some perm =>
      simpa [Sparse.Item.effective, hEntry] using valid.reachable off perm hEntry enabled
  generalize item.info.defaultPerm = base at before ⊢
  generalize item.effective off = old at h before
  obtain ⟨init, perm⟩ := old
  cases hl : rel.isLocal <;> cases prot <;> cases init <;> cases perm
  all_goals try (rename_i conflict; cases conflict)
  all_goals
    simp [applyAccessPerm, applyAccessPermInner, hl, afterAccessInit, bind] at h <;> cases h
  all_goals try exact before
  all_goals cases base
  all_goals try (rename_i conflict; cases conflict)
  all_goals simp_all [Sparse.permissionReaches]

private theorem item_read_valid (item next : Sparse.Item) (calls : List CallId) (via : Tag)
    (offsets : List Int) (valid : item.Valid) (h : item.read calls via offsets = some next) :
    next.Valid := by
  unfold Sparse.Item.read at h
  split at h
  · rename_i succeeds
    cases h
    obtain ⟨keys, support⟩ := valid.finite
    refine ⟨⟨offsets ++ keys, ?_⟩, valid.defaultValid, ?_, ?_, ?_⟩
    · intro off present
      by_cases inside : off ∈ offsets
      · simp [inside]
      · exact List.mem_append_right _ (support off (by simpa [inside] using present))
    · intro off hasProtector
      have old := valid.reservedIM off hasProtector
      by_cases inside : off ∈ offsets
      · have ok := List.all_eq_true.mp succeeds off inside
        cases hread : item.readAt calls via off with
        | none => simp [hread] at ok
        | some perm =>
          simpa [Sparse.Item.effective, inside, hread] using
            read_perm_ne_reservedIM _ _ _ _ hread old
      · simpa [Sparse.Item.effective, inside] using old
    · intro off perm entry
      by_cases inside : off ∈ offsets
      · exact applyAccessPerm_preserves_wellFormed _ _ _ _ _
          (effective_valid item valid off) (by simpa [inside, Sparse.Item.readAt] using entry)
      · exact valid.initialized off perm (by simpa [inside] using entry)
    · intro off perm entry enabled
      by_cases inside : off ∈ offsets
      · exact read_perm_reachable item valid off perm _ _ (by simpa [inside, Sparse.Item.readAt] using entry) enabled
      · exact valid.reachable off perm (by simpa [inside] using entry) enabled
  · cases h

private theorem tree_read_valid (items next : Sparse.Tree) (calls : List CallId) (via : Tag)
    (offsets : List Int) (valid : ∀ item ∈ items, item.Valid)
    (h : items.mapM (fun (item : Sparse.Item) => item.read calls via offsets) = some next) :
    ∀ item ∈ next, item.Valid := by
  induction items generalizing next with
  | nil => simp [pure] at h; subst next; simp
  | cons item rest ih =>
    cases head : item.read calls via offsets with
    | none => simp [List.mapM_cons, bind, head] at h
    | some first =>
      cases tail : rest.mapM (fun (item : Sparse.Item) => item.read calls via offsets) with
      | none => simp [List.mapM_cons, bind, head, tail] at h
      | some more =>
        simp [List.mapM_cons, bind, pure, head, tail] at h
        subst next
        exact List.forall_mem_cons.mpr
          ⟨item_read_valid _ _ _ _ _ (valid item (by simp)) head,
            ih more (fun i hi => valid i (List.mem_cons_of_mem _ hi)) tail⟩

private theorem blocks_read_valid (blocks next : Sparse.Blocks) (calls : List CallId)
    (p : Sparse.Place) (valid : ∀ b tree, blocks b = some tree → ∀ item ∈ tree, item.Valid)
    (h : blocks.read calls p = some next) :
    ∀ b tree, next b = some tree → ∀ item ∈ tree, item.Valid := by
  obtain ⟨items, more, lookup, step, rfl⟩ := blocks_read_inv _ _ _ _ h
  intro b tree htree
  by_cases hb : b = p.location.1
  · subst b
    simp at htree
    subst tree
    exact tree_read_valid _ _ _ _ _ (valid _ _ lookup) step
  · exact valid _ _ (by simpa [hb] using htree)

theorem copy_preserves_valid (s next : Sparse.State) (p : Sparse.Place) (v : Sparse.Value)
    (valid : s.Valid) (h : s.copy p = some (v, next)) : next.Valid := by
  obtain ⟨heapEq, layoutEq, callsEq, tagEq, callEq⟩ := copy_frame _ _ _ _ h
  refine ⟨by simpa [heapEq, layoutEq, callsEq, tagEq, callEq] using valid.metadata, ?_⟩
  by_cases zero : p.size = 0
  · simp [Sparse.State.copy, zero] at h
    simpa [← h.2] using valid.items
  · obtain ⟨_, blocks, read, rfl⟩ := (copy_positive_iff _ _ _ _ zero).mp h
    exact blocks_read_valid _ _ _ _ valid.items read

theorem project_valid (s : Sparse.State) (valid : s.Valid) : s.project.ReadWellFormed := by
  constructor
  · intro b a c
    cases h : s.blocks b <;>
      simp [Sparse.State.project, Sparse.Blocks.project, h, List.map_map, Sparse.Item.project]
  · intro loc tree atLoc
    obtain ⟨b, off⟩ := loc
    cases h : s.blocks b with
    | none => simp [Sparse.State.project, Sparse.Blocks.project, h] at atLoc
    | some items =>
      simp [Sparse.State.project, Sparse.Blocks.project, h] at atLoc
      subst tree
      intro node mem
      obtain ⟨item, hin, rfl⟩ := List.mem_map.mp mem
      exact effective_valid item (valid.items b items h item hin) off

theorem copy_project_some_iff (s : Sparse.State) (p : Sparse.Place)
    (v : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Value) (final : AddressedState) :
    s.project.copy (p.project s.blocks.layout) = some (v, final) ↔
      ∃ raw next, s.copy p = some (raw, next) ∧
        raw.map (Sparse.Scalar.project s.blocks.layout) = v ∧ next.project = final := by
  rw [← copy_project]
  cases h : s.copy p with
  | none => simp
  | some result =>
    obtain ⟨raw, next⟩ := result
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun h => ⟨raw, next, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      exact h

theorem prefix_endpoint_project_iff (other : StepRelation) (x y : String) (a b : Sparse.Place)
    (body : Expr) (s : Sparse.State) (last : Expr) (final : AddressedState) (distinct : x ≠ y) :
    Steps (Step other) 4
        (adjacentReads x y (a.project s.blocks.layout) (b.project s.blocks.layout) body)
        s.project last final ↔
      ∃ next, Sparse.PrefixEndpoint x y a b body s last next ∧ next.project = final := by
  rw [adjacentReads_four_steps_iff _ _ _ _ _ _ _ _ _ distinct]
  constructor
  · rintro ⟨va, first, vb, copyA, copyB, substEq⟩
    obtain ⟨rawA, mid, stepA, rfl, rfl⟩ := (copy_project_some_iff _ _ _ _).mp copyA
    have layout := (copy_frame _ _ _ _ stepA).2.1
    rw [← layout] at copyB
    obtain ⟨rawB, next, stepB, rfl, rfl⟩ := (copy_project_some_iff _ _ _ _).mp copyB
    exact ⟨next, ⟨rawA, mid, rawB, stepA, stepB, substEq⟩, rfl⟩
  · rintro ⟨next, ⟨va, mid, vb, stepA, stepB, substEq⟩, rfl⟩
    have copyA := (copy_project_some_iff s a
      (va.map (Sparse.Scalar.project s.blocks.layout)) mid.project).mpr ⟨va, mid, stepA, rfl, rfl⟩
    have copyB := (copy_project_some_iff mid b
      (vb.map (Sparse.Scalar.project mid.blocks.layout)) next.project).mpr ⟨vb, next, stepB, rfl, rfl⟩
    rw [(copy_frame _ _ _ _ stepA).2.1] at copyB substEq
    exact ⟨_, mid.project, _, copyA, copyB, substEq⟩

/-- The additional information erased by effective lookup at one location. -/
private def presence (blocks : Sparse.Blocks) (loc : Location) : Option (List Bool) :=
  (blocks loc.1).map (List.map fun item => (item.entries loc.2).isSome)

private theorem tree_read_presence (items next : Sparse.Tree) (calls : List CallId) (via : Tag)
    (offsets : List Int) (off : Int)
    (read : items.mapM (fun (item : Sparse.Item) => item.read calls via offsets) = some next) :
    next.map (fun item => (item.entries off).isSome) =
      items.map (fun item => decide (off ∈ offsets) || (item.entries off).isSome) := by
  let observed (item : Sparse.Item) := (item.entries off).isSome
  have agree (item : Sparse.Item) (mem : item ∈ items) :
      (item.read calls via offsets).map observed =
        pure (decide (off ∈ offsets) || observed item) := by
    have ok := (mapM_isSome_iff items (fun item => item.read calls via offsets)).mp
      (by simp [read]) item mem
    unfold Sparse.Item.read at ok ⊢
    by_cases checks : offsets.all (fun off => (item.readAt calls via off).isSome) = true
    · simp only [checks, ↓reduceIte, Option.map_some]
      by_cases inside : off ∈ offsets
      · have atOff := List.all_eq_true.mp checks off inside
        simp [observed, inside, atOff, pure]
      · simp [observed, inside, pure]
    · simp [checks] at ok
  have mapped := mapM_map_result items (fun item => item.read calls via offsets) observed
  rw [read, mapM_congr items agree, List.mapM_pure] at mapped
  exact Option.some.inj mapped

private theorem blocks_read_presence (blocks next : Sparse.Blocks) (calls : List CallId)
    (p : Sparse.Place) (loc : Location) (h : blocks.read calls p = some next) :
    presence next loc =
      (presence blocks loc).map (List.map fun old => decide (loc ∈ p.locations) || old) := by
  obtain ⟨items, more, lookup, step, rfl⟩ := blocks_read_inv _ _ _ _ h
  obtain ⟨b, off⟩ := loc
  by_cases same : b = p.location.1
  · subst b
    simp [presence, lookup, mem_locations, List.map_map, Function.comp_def,
      tree_read_presence _ _ _ _ _ off step]
  · simp [presence, same, mem_locations, Option.map_map]

private theorem copy_presence (s next : Sparse.State) (p : Sparse.Place) (v : Sparse.Value)
    (loc : Location) (h : s.copy p = some (v, next)) :
    presence next.blocks loc =
      (presence s.blocks loc).map (List.map fun old => decide (loc ∈ p.locations) || old) := by
  by_cases zero : p.size = 0
  · simp [Sparse.State.copy, zero] at h
    simp [← h.2, Sparse.Place.locations, Sparse.Place.offsets, zero]
  · obtain ⟨_, blocks, read, rfl⟩ := (copy_positive_iff _ _ _ _ zero).mp h
    exact blocks_read_presence _ _ _ _ _ read

private theorem tree_eq_of_observations (a b : Sparse.Tree)
    (metadata : a.map Sparse.Item.info = b.map Sparse.Item.info)
    (perms : ∀ off, a.map (Sparse.Item.project off) = b.map (Sparse.Item.project off))
    (entries : ∀ off, a.map (fun item => (item.entries off).isSome) =
      b.map (fun item => (item.entries off).isSome)) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at metadata
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at metadata perms entries
      have sameEntries : x.entries = y.entries := by
        funext off
        have perm := congrArg Node.perm (perms off).1
        have present := (entries off).1
        change x.effective off = y.effective off at perm
        cases hx : x.entries off <;> cases hy : y.entries off <;>
          simp_all [Sparse.Item.effective]
      have same : x = y := by
        cases x
        cases y
        cases metadata.1
        cases sameEntries
        rfl
      rw [same, ih _ metadata.2 (fun off => (perms off).2) (fun off => (entries off).2)]

private theorem blocks_eq_of_observations (a b : Sparse.Blocks) (layout : a.layout = b.layout)
    (project : a.project = b.project) (entries : ∀ loc, presence a loc = presence b loc) :
    a = b := by
  funext block
  have same := congrFun layout block
  cases ha : a block <;> cases hb : b block <;> simp [Sparse.Blocks.layout, ha, hb] at same ⊢
  apply tree_eq_of_observations _ _ same
  · intro off
    simpa [Sparse.Blocks.project, ha, hb] using congrFun project (block, off)
  · intro off
    simpa [presence, ha, hb] using entries (block, off)

private theorem copy_pair_final_eq (a b : Sparse.Place) (s midA midB left right : Sparse.State)
    (va vb va' vb' : Sparse.Value)
    (stepA : s.copy a = some (va, midA)) (stepAB : midA.copy b = some (vb, left))
    (stepB : s.copy b = some (vb', midB)) (stepBA : midB.copy a = some (va', right))
    (project : left.project = right.project) : left = right := by
  obtain ⟨hA, lA, cA, tA, nA⟩ := copy_frame _ _ _ _ stepA
  obtain ⟨hAB, lAB, cAB, tAB, nAB⟩ := copy_frame _ _ _ _ stepAB
  obtain ⟨hB, lB, cB, tB, nB⟩ := copy_frame _ _ _ _ stepB
  obtain ⟨hBA, lBA, cBA, tBA, nBA⟩ := copy_frame _ _ _ _ stepBA
  have blocksEq : left.blocks = right.blocks := by
    apply blocks_eq_of_observations _ _ ((lAB.trans lA).trans (lBA.trans lB).symm)
      (congrArg AddressedState.forest project)
    intro loc
    rw [copy_presence _ _ _ _ loc stepAB, copy_presence _ _ _ _ loc stepA,
      copy_presence _ _ _ _ loc stepBA, copy_presence _ _ _ _ loc stepB]
    by_cases ha : loc ∈ a.locations <;> by_cases hb : loc ∈ b.locations <;>
      simp [ha, hb, Option.map_map, List.map_map, Function.comp_def]
  cases left
  cases right
  simp only [Sparse.State.mk.injEq]
  exact ⟨(hAB.trans hA).trans (hBA.trans hB).symm, blocksEq,
    (cAB.trans cA).trans (cBA.trans cB).symm, (tAB.trans tA).trans (tBA.trans tB).symm,
    (nAB.trans nA).trans (nBA.trans nB).symm⟩

theorem copy_value (s next : Sparse.State) (p : Sparse.Place) (v : Sparse.Value)
    (step : s.copy p = some (v, next)) : p.locations.mapM s.heap = some v := by
  by_cases zero : p.size = 0
  · simp [Sparse.State.copy, zero] at step
    simp [Sparse.Place.locations, Sparse.Place.offsets, zero, ← step.1, pure]
  · exact ((copy_positive_iff s next p v zero).mp step).1

theorem copy_pair_swap (s mid final : Sparse.State) (a b : Sparse.Place) (va vb : Sparse.Value)
    (stepA : s.copy a = some (va, mid)) (stepAB : mid.copy b = some (vb, final)) :
    ∃ rev, s.copy b = some (vb, rev) ∧ rev.copy a = some (va, final) := by
  have copyA := (copy_project_some_iff s a _ _).mpr ⟨va, mid, stepA, rfl, rfl⟩
  have copyAB := (copy_project_some_iff mid b _ _).mpr ⟨vb, final, stepAB, rfl, rfl⟩
  obtain ⟨heapA, layoutA, _⟩ := copy_frame _ _ _ _ stepA
  rw [layoutA] at copyAB
  have commute := s.project.copy_commutes (a.project s.blocks.layout) (b.project s.blocks.layout)
  simp only [copyA, copyAB, bind, pure, Option.bind_some] at commute
  symm at commute
  obtain ⟨⟨vB, next⟩, revB, rest⟩ := Option.bind_eq_some_iff.mp commute
  obtain ⟨⟨vA, finish⟩, revBA, result⟩ := Option.bind_eq_some_iff.mp rest
  change some (vA, vB, finish) = some (_, _, final.project) at result
  have finishEq := congrArg (fun data => data.2.2) (Option.some.inj result)
  change finish = final.project at finishEq
  rw [finishEq] at revBA
  obtain ⟨rawB, midB, stepB, _, rfl⟩ := (copy_project_some_iff s b _ _).mp revB
  obtain ⟨heapB, layoutB, _⟩ := copy_frame _ _ _ _ stepB
  change midB.project.copy (a.project s.blocks.layout) = _ at revBA
  rw [← layoutB] at revBA
  obtain ⟨rawA, finalB, stepBA, _, project⟩ := (copy_project_some_iff midB a _ _).mp revBA
  have rawBEq : rawB = vb := by
    have sameRead := copy_value _ _ _ _ stepAB
    rw [heapA, copy_value _ _ _ _ stepB] at sameRead
    exact Option.some.inj sameRead
  have rawAEq : rawA = va := by
    have sameRead := copy_value _ _ _ _ stepBA
    rw [heapB, copy_value _ _ _ _ stepA] at sameRead
    exact (Option.some.inj sameRead).symm
  have finalEq := copy_pair_final_eq _ _ _ _ _ _ _ _ _ _ _ stepA stepAB stepB stepBA project.symm
  exact ⟨midB, by simpa only [rawBEq] using stepB,
    by simpa only [rawAEq, ← finalEq] using stepBA⟩

private theorem prefix_endpoint_swap (x y : String) (a b : Sparse.Place) (body last : Expr)
    (s final : Sparse.State) (distinct : x ≠ y) :
    Sparse.PrefixEndpoint x y a b body s last final →
      Sparse.PrefixEndpoint y x b a body s last final := by
  rintro ⟨va, mid, vb, stepA, stepAB, endpoint⟩
  obtain ⟨rev, stepB, stepBA⟩ := copy_pair_swap s mid final a b va vb stepA stepAB
  rw [(copy_frame _ _ _ _ stepA).2.1] at endpoint
  refine ⟨vb, rev, va, stepB, stepBA, ?_⟩
  rw [(copy_frame _ _ _ _ stepB).2.1, ← Expr.subst_commutes x y _ _ distinct]
  exact endpoint

theorem read_reorder_sparse_four (x y : String) (a b : Sparse.Place) (body : Expr)
    (s : Sparse.State) (last : Expr) (final : Sparse.State)
    (distinct : x ≠ y) (_valid : s.Valid) : Sparse.PrefixEndpoint x y a b body s last final ↔
      Sparse.PrefixEndpoint y x b a body s last final :=
  ⟨prefix_endpoint_swap x y a b body last s final distinct,
    prefix_endpoint_swap y x b a body last s final distinct.symm⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sparse
