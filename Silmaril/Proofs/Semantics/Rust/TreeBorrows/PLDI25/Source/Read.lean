module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source

theorem effective_wf {item : Sparse.Item} (valid : item.Valid) (off : Int) :
    (item.effective off).WellFormed := by
  cases found : item.entries off with
  | some old => simpa [Sparse.Item.effective, found] using valid.initialized off old found
  | none => simpa [Sparse.Item.effective, found, LazyPermission.WellFormed] using valid.defaultValid

private theorem key_unique {α : Type} {items : List α} {a b : α} {key : α → Nat}
    (unique : (items.map key).Nodup) (ha : a ∈ items) (hb : b ∈ items)
    (same : key a = key b) : a = b := by
  induction items with
  | nil => simp at ha
  | cons head rest ih =>
    simp only [List.mem_cons] at ha hb
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at unique
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact (unique.1 ⟨b, hb, same.symm⟩).elim
    · exact (unique.1 ⟨a, ha, same⟩).elim
    · exact ih unique.2 ha hb

private theorem child_prefix {tree : Sparse.Tree} {parent child : Sparse.Item}
    (unique : ((tree.map Sparse.Item.info).map Sparse.ItemInfo.tag).Nodup)
    (realized : ∀ parents tag rest, child.info.ancestors = parents ++ tag :: rest →
      ∃ item ∈ tree.map Sparse.Item.info, item.tag = tag ∧ item.ancestors = parents)
    (hp : parent ∈ tree) (descendant : childOrSelf parent child) :
    parent.info.path <+: child.info.path := by
  rcases descendant with rfl | descendant
  · exact List.prefix_refl _
  obtain ⟨parents, rest, ancestry⟩ := List.mem_iff_append.mp descendant
  obtain ⟨ancestor, ha, tag, path⟩ := realized parents parent.info.tag rest ancestry
  have equal : ancestor = parent.info := by
    exact key_unique unique ha (List.mem_map_of_mem hp) tag
  refine ⟨rest ++ [child.info.tag], ?_⟩
  simp [Sparse.ItemInfo.path, ancestry, ← equal, path, List.append_assoc]

private theorem read_result {rel : Relation} {live : Bool} {old new : LazyPermission}
    (read : applyAccessPerm .read rel live old = some new) (wf : old.WellFormed) :
    new.init = afterAccessInit rel old.init ∧
    (new.permission = .active → old.permission = .active ∧ rel.isLocal = true) ∧
    (new.permission = .disabled → old.permission = .disabled) ∧
    (rel.isLocal = true → new.permission = old.permission) ∧
    (rel.isLocal = false →
      (new.permission = .active ∨
        (live = true ∨ new.permission = .frozen ∨ new.permission = .reserved false ∨
          new.permission = .reserved true) ∧ new.init = .initialized) →
      old.permission = .active ∨
        (live = true ∨ old.permission = .frozen ∨ old.permission = .reserved false ∨
          old.permission = .reserved true) ∧ old.init = .initialized) := by
  cases old with
  | mk init perm =>
    cases localAccess : rel.isLocal <;> cases live <;> cases init <;> cases perm <;>
      simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit, LazyPermission.WellFormed, bind]
    all_goals try split at read
    all_goals (subst_vars; simp_all)
    all_goals (cases read; simp)

private theorem mapM_preimage {calls : List CallId} {via : Tag} {offsets : List Int}
    {old next : Sparse.Tree} {post : Sparse.Item}
    (mapped : old.mapM (fun item => item.read calls via offsets) = some next)
    (mem : post ∈ next) : ∃ item ∈ old, item.read calls via offsets = some post := by
  induction old generalizing next with
  | nil => simp [pure] at mapped
           subst next
           simp at mem
  | cons item rest ih =>
    cases head : item.read calls via offsets with
    | none => simp [List.mapM_cons, bind, head] at mapped
    | some first =>
      cases tail : rest.mapM (fun i => i.read calls via offsets) with
      | none => simp [List.mapM_cons, bind, head, tail] at mapped
      | some more =>
        simp [List.mapM_cons, bind, pure, head, tail] at mapped
        subst next
        rcases List.mem_cons.mp mem with rfl | other
        · exact ⟨item, List.mem_cons_self, head⟩
        · obtain ⟨pre, hp, read⟩ := ih tail other
          exact ⟨pre, List.mem_cons_of_mem _ hp, read⟩

private theorem selected_read {p : Sparse.Place} {calls : List CallId}
    {blocks next : Sparse.Blocks} (read : blocks.read calls p = some next) :
    ∃ old new : Sparse.Tree, blocks p.location.1 = some old ∧ next p.location.1 = some new ∧
      (∀ b, b ≠ p.location.1 → next b = blocks b) ∧
      ∃ via ∈ old, old.mapM (fun item => item.read calls via.info.path p.offsets) = some new := by
  unfold Sparse.Blocks.read at read
  cases found : blocks p.location.1 with
  | none => simp [found, bind] at read
  | some old =>
    simp only [found, bind, Option.bind_some] at read
    split at read
    next present =>
      let infos := old.map Sparse.Item.info
      have hit : ∃ info, infos.find? (fun i => i.tag == p.tag) = some info := by
        cases lookup : infos.find? (fun i => i.tag == p.tag) with
        | some info => exact ⟨info, rfl⟩
        | none =>
          obtain ⟨info, mem, test⟩ := List.any_eq_true.mp present
          exact ((List.find?_eq_none.mp lookup) info mem test).elim
      obtain ⟨info, lookup⟩ := hit
      obtain ⟨via, member, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some lookup)
      have path : Sparse.tagPath infos p.tag = via.info.path := by simp [Sparse.tagPath, lookup]
      change (old.mapM (fun item => item.read calls (Sparse.tagPath infos p.tag) p.offsets) >>= _) = _ at read
      rw [path] at read
      cases mapped : old.mapM (fun item => item.read calls via.info.path p.offsets) with
      | none => simp [mapped] at read
      | some new =>
        simp only [mapped, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at read
        subst next
        exact ⟨old, new, rfl, by simp, fun b ne => by simp [ne], via, member,
          mapped⟩
    next => contradiction

private theorem read_preimage {calls : List CallId} {via : Tag} {offsets : List Int}
    {old next : Sparse.Tree} {post : Sparse.Item} (mem : post ∈ next)
    (mapped : old.mapM (fun item => item.read calls via offsets) = some next) :
    ∃ item ∈ old, item.info = post.info ∧
      (∀ off ∈ offsets, item.readAt calls via off = some (post.effective off) ∧
        post.entries off = some (post.effective off)) ∧
      ∀ off, off ∉ offsets → post.entries off = item.entries off := by
  obtain ⟨item, member, step⟩ := mapM_preimage mapped mem
  unfold Sparse.Item.read at step
  split at step
  next success =>
    cases Option.some.inj step
    refine ⟨item, member, rfl, ?_, ?_⟩
    · intro off covered
      obtain ⟨entry, run⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp success off covered)
      simp [Sparse.Item.effective, covered, run]
    · intro off outside
      simp [outside]
  next => contradiction

private theorem read_root {s : Sparse.State} {p : Sparse.Place} {via root new : Sparse.Item}
    {off : Int} (input : rootHeap s p.location.1 root) (allocated : s.heap (p.location.1, off) ≠ none)
    (rootPrefix : root.info.path <+: via.info.path)
    (run : root.readAt s.calls via.info.path off = some (new.effective off))
    (entry : new.entries off = some (new.effective off)) :
    (match new.entries off with
      | some ⟨.initialized, .active⟩ => s.heap (p.location.1, off) ≠ none
      | some ⟨.lazy, .disabled⟩ | none => s.heap (p.location.1, off) = none
      | _ => False) := by
  have old : root.entries off = some ⟨.initialized, .active⟩ := by
    have atOff := input off
    cases found : root.entries off with
    | none => exact (allocated (by simpa [found] using atOff)).elim
    | some value =>
      obtain ⟨init, permission⟩ := value
      cases init <;> cases permission <;> simp_all
  have localAccess := (accessRelation_isLocal_iff ..).mpr rootPrefix
  have result : new.effective off = ⟨.initialized, .active⟩ := by
    unfold Sparse.Item.readAt at run
    rw [show root.effective off = ⟨.initialized, .active⟩ by simp [Sparse.Item.effective, old]] at run
    cases h : protectorActive s.calls root.info.protector <;>
      simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localAccess, h] using run.symm
  simp [entry, result, allocated]

private theorem scan_allocated {heap : Sparse.Heap} {loc : Location}
    {locs : List Location} {values : Sparse.Value}
    (scan : locs.mapM heap = some values) (mem : loc ∈ locs) : heap loc ≠ none := by
  induction locs generalizing values with
  | nil => simp at mem
  | cons head rest ih =>
    cases found : heap head with
    | none => simp [List.mapM_cons, bind, found] at scan
    | some value =>
      rcases List.mem_cons.mp mem with rfl | member
      · simp [found]
      · cases tail : rest.mapM heap with
        | none => simp [List.mapM_cons, bind, found, tail] at scan
        | some result => exact ih tail member

theorem copy_preserves_wf {s next : Sparse.State} {p : Sparse.Place} {v : Sparse.Value}
    (wf : StateWF s) (step : s.copy p = some (v, next)) : StateWF next := by
  by_cases zero : p.size = 0
  · rw [Sparse.State.copy_zero _ _ zero] at step
    cases Option.some.inj step
    exact wf
  have valid := s.copy_preserves_valid next p v wf.toValid step
  obtain ⟨scan, blocks, read, rfl⟩ := (Sparse.State.copy_positive_iff _ _ _ _ zero).mp step
  obtain ⟨old, new, before, after, frame, via, viaMem, mapped⟩ := selected_read read
  have layout : s.blocks.layout p.location.1 = some (old.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, before]
  obtain ⟨_, unique, ⟨rootInfo, rootMem, rootAnc, _, _, rootAll⟩, metadata⟩ :=
    wf.metadata.treeValid _ _ layout
  have localParent {parent child : Sparse.Item} (hp : parent ∈ old) (hc : child ∈ old)
      (relation : childOrSelf parent child)
      (localChild : (accessRelation child.info.path via.info.path).isLocal = true) :
      (accessRelation parent.info.path via.info.path).isLocal = true := by
    have parentPrefix := child_prefix unique (metadata child.info (List.mem_map_of_mem hc)).2.2 hp relation
    exact (accessRelation_isLocal_iff ..).mpr
      (parentPrefix.trans ((accessRelation_isLocal_iff ..).mp localChild))
  have rootLocal {root : Sparse.Item} (mem : root ∈ old) (anc : root.info.ancestors = []) :
      root.info.path <+: via.info.path := by
    have rootEq : root.info = rootInfo := by
      rcases rootAll root.info (List.mem_map_of_mem mem) with equal | impossible
      · exact equal
      · simp [anc] at impossible
    rcases rootAll via.info (List.mem_map_of_mem viaMem) with same | desc
    · rw [rootEq, same]
      exact List.prefix_refl _
    · obtain ⟨prefixItems, suffix, ancestry⟩ := List.mem_iff_append.mp desc
      obtain ⟨item, itemMem, tag, parents⟩ :=
        (metadata via.info (List.mem_map_of_mem viaMem)).2.2 _ _ _ ancestry
      have eq := key_unique unique itemMem rootMem tag
      have empty : prefixItems = [] := parents.symm.trans (eq ▸ rootAnc)
      exact ⟨suffix ++ [via.info.tag], by simp [Sparse.ItemInfo.path, rootEq, rootAnc, ancestry, empty]⟩
  have transportChild {a c parent child : Sparse.Item} (ha : a ∈ old) (hc : c ∈ old)
      (ia : a.info = parent.info) (ic : c.info = child.info)
      (rel : childOrSelf parent child) : childOrSelf a c := by
    rcases rel with rfl | anc
    · refine Or.inl (key_unique (key := fun item => item.info.tag) ?_ ha hc ?_)
      · simpa [List.map_map, Function.comp_def] using unique
      · rw [ia, ic]
    · exact Or.inr (by simpa [ia, ic] using anc)
  have unchanged {item post : Sparse.Item} {off : Int} (info : item.info = post.info)
      (entry : post.entries off = item.entries off) : post.effective off = item.effective off := by
    simp [Sparse.Item.effective, entry, ← info]
  have effects {item post : Sparse.Item} {off : Int} (mem : item ∈ old)
      (run : item.readAt s.calls via.info.path off = some (post.effective off)) :=
    read_result run (effective_wf (wf.items _ _ before item mem) off)
  refine ⟨valid, ?_, ?_, ?_, ?_, ?_⟩
  · intro b tree found post member anc off
    change blocks b = some tree at found
    by_cases selected : b = p.location.1
    · subst b
      rw [after] at found
      cases Option.some.inj found
      obtain ⟨item, mem, info, touched, untouched⟩ := read_preimage member mapped
      have oldAnc : item.info.ancestors = [] := by simpa [info] using anc
      have oldRoot := wf.roots _ _ before item mem oldAnc
      by_cases covered : off ∈ p.offsets
      · have live := scan_allocated scan (List.mem_map_of_mem covered)
        exact read_root oldRoot live (rootLocal mem oldAnc)
          (touched off covered).1 (touched off covered).2
      · simpa only [untouched off covered] using oldRoot off
    · rw [frame b selected] at found
      exact wf.roots b tree found post member anc off
  · intro b tree found parent hp child hc rel off initialized
    change blocks b = some tree at found
    by_cases selected : b = p.location.1
    · subst b
      rw [after] at found
      cases Option.some.inj found
      obtain ⟨a, ha, ia, ra, ua⟩ := read_preimage hp mapped
      obtain ⟨c, hcm, ic, rc, uc⟩ := read_preimage hc mapped
      have desc := transportChild ha hcm ia ic rel
      have inherit := wf.moreInit _ _ before a ha c hcm desc off
      by_cases covered : off ∈ p.offsets
      · have ca := (effects hcm (rc off covered).1).1
        have pa := (effects ha (ra off covered).1).1
        cases lc : (accessRelation c.info.path via.info.path).isLocal
        · have ci : (c.effective off).init = .initialized := by
            simpa [afterAccessInit, lc, initialized] using ca.symm
          rw [pa, inherit ci]
          simp [afterAccessInit]
        · simp [pa, afterAccessInit, localParent ha hcm desc lc]
      · rw [unchanged ic (uc off covered)] at initialized
        rw [unchanged ia (ua off covered)]
        exact inherit initialized
    · rw [frame b selected] at found
      exact wf.moreInit b tree found parent hp child hc rel off initialized
  · intro b tree found parent hp child hc rel off active
    change blocks b = some tree at found
    by_cases selected : b = p.location.1
    · subst b
      rw [after] at found
      cases Option.some.inj found
      obtain ⟨a, ha, ia, ra, ua⟩ := read_preimage hp mapped
      obtain ⟨c, hcm, ic, rc, uc⟩ := read_preimage hc mapped
      have desc := transportChild ha hcm ia ic rel
      have inherit := wf.moreActive _ _ before a ha c hcm desc off
      by_cases covered : off ∈ p.offsets
      · obtain ⟨wasActive, localChild⟩ := (effects hcm (rc off covered).1).2.1 active
        rw [(effects ha (ra off covered).1).2.2.2.1 (localParent ha hcm desc localChild)]
        exact inherit wasActive
      · rw [unchanged ic (uc off covered)] at active
        rw [unchanged ia (ua off covered)]
        exact inherit active
    · rw [frame b selected] at found
      exact wf.moreActive b tree found parent hp child hc rel off active
  · intro b tree found parent hp child hc rel off initialized live disabled
    change blocks b = some tree at found
    by_cases selected : b = p.location.1
    · subst b
      rw [after] at found
      cases Option.some.inj found
      obtain ⟨a, ha, ia, ra, ua⟩ := read_preimage hp mapped
      obtain ⟨c, hcm, ic, rc, uc⟩ := read_preimage hc mapped
      have desc := transportChild ha hcm ia ic rel
      have inherit := wf.protectedParents _ _ before a ha c hcm desc off
      have wasLive : protectorActive s.calls c.info.protector = true := by simpa [ic] using live
      by_cases covered : off ∈ p.offsets
      · cases lc : (accessRelation c.info.path via.info.path).isLocal
        · have ci : (c.effective off).init = .initialized := by
            simpa [afterAccessInit, lc, initialized] using (effects hcm (rc off covered).1).1.symm
          exact inherit ci wasLive ((effects ha (ra off covered).1).2.2.1 disabled)
        · have localRead := localParent ha hcm desc lc
          have oldDisabled := (effects ha (ra off covered).1).2.2.1 disabled
          have run := (ra off covered).1
          simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner, localRead, oldDisabled] at run
      · rw [unchanged ic (uc off covered)] at initialized
        rw [unchanged ia (ua off covered)] at disabled
        exact inherit initialized wasLive disabled
    · rw [frame b selected] at found
      exact wf.protectedParents b tree found parent hp child hc rel off initialized live disabled
  · intro b tree found first hf second hs cousin off controlled active
    change blocks b = some tree at found
    by_cases selected : b = p.location.1
    · subst b
      rw [after] at found
      cases Option.some.inj found
      obtain ⟨a, ha, ia, ra, ua⟩ := read_preimage hf mapped
      obtain ⟨c, hcm, ic, rc, uc⟩ := read_preimage hs mapped
      have oldCousin : accessRelation a.info.path c.info.path = .cousin := by simpa [ia, ic] using cousin
      have inherit := wf.noActiveCousins _ _ before a ha c hcm oldCousin off
      by_cases covered : off ∈ p.offsets
      · obtain ⟨oldActive, localSecond⟩ := (effects hcm (rc off covered).1).2.1 active
        have foreignFirst : (accessRelation a.info.path via.info.path).isLocal = false := by
          cases localFirst : (accessRelation a.info.path via.info.path).isLocal
          · rfl
          · have left := (accessRelation_isLocal_iff ..).mp localFirst
            have right := (accessRelation_isLocal_iff ..).mp localSecond
            unfold accessRelation at oldCousin
            split at oldCousin
            · contradiction
            split at oldCousin
            · contradiction
            split at oldCousin
            · contradiction
            rename_i notLeft notRight
            rcases List.prefix_or_prefix_of_prefix left right with ac | ca
            · exact (notLeft (List.isPrefixOf_iff_prefix.mpr ac)).elim
            · exact (notRight (List.isPrefixOf_iff_prefix.mpr ca)).elim
        apply inherit ?_ oldActive
        apply (effects ha (ra off covered).1).2.2.2.2 foreignFirst
        simpa [activeOrProtectedInit, ia] using controlled
      · rw [unchanged ic (uc off covered)] at active
        apply inherit ?_ active
        simpa [activeOrProtectedInit, ia, unchanged ia (ua off covered)] using controlled
    · rw [frame b selected] at found
      exact wf.noActiveCousins b tree found first hf second hs cousin off controlled active

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source
