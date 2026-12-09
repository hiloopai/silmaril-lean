module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Write

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open ProtectedWrite ProtectorEnd

-- Ancestry and the pointwise write.

private theorem local_iff {a b : Tag} : (accessRelation a b).isLocal = true ↔ a <+: b := by
  by_cases h : a = b
  · simp [accessRelation, h, Relation.isLocal]
  · by_cases pref : a <+: b
    · simp [accessRelation, h, pref, Relation.isLocal]
    · by_cases rev : b <+: a <;> simp [accessRelation, h, pref, rev, Relation.isLocal]

private theorem descendant_iff {a b : Tag} :
    (accessRelation a b).isFromAncestor = true ↔ b <+: a ∧ a ≠ b := by
  by_cases h : a = b
  · simp [accessRelation, h, Relation.isFromAncestor]
  · by_cases pref : a <+: b
    · have rev : ¬ b <+: a := fun p => h (pref.eq_of_length_le p.length_le)
      simp [accessRelation, h, pref, rev, Relation.isFromAncestor]
    · by_cases rev : b <+: a <;> simp [accessRelation, h, pref, rev, Relation.isFromAncestor]

private theorem cousin_of_foreign {a b : Tag} (h : (accessRelation a b).isLocal = false)
    (d : (accessRelation a b).isFromAncestor = false) : accessRelation a b = .cousin := by
  cases heq : accessRelation a b <;> simp_all [Relation.isLocal, Relation.isFromAncestor]

private theorem cousin_symm {a b : Tag} (h : accessRelation a b = .cousin) :
    accessRelation b a = .cousin := by
  unfold accessRelation at h
  split at h
  · contradiction
  · rename_i ne
    split at h
    · contradiction
    · rename_i noPref
      split at h
      · contradiction
      · rename_i noRev
        simp [accessRelation, Ne.symm ne, noPref, noRev]

private theorem mem_of_same_tag {tree : Sparse.Tree} (unique : (tree.map (·.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ tree) (hb : b ∈ tree) (same : a.info.tag = b.info.tag) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have equal : (tree.map (·.info.tag))[i]'(by simpa using hi) =
      (tree.map (·.info.tag))[j]'(by simpa using hj) := by simpa using same
  have indices := unique.getElem_inj.mp equal
  subst j
  rfl

theorem child_or_self {tree : Sparse.Tree} (unique : (tree.map (·.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ tree) (hb : b ∈ tree) (pref : a.info.path <+: b.info.path) :
    Source.childOrSelf a b := by
  have mem : a.info.tag ∈ b.info.path := pref.mem (by simp [Sparse.ItemInfo.path])
  rcases List.mem_append.mp mem with parent | self
  · exact Or.inr parent
  · exact Or.inl (mem_of_same_tag unique ha hb (List.mem_singleton.mp self))

theorem immediate_children {s : Sparse.State} (wf : Source.StateWF s)
    {b : Block} {tree : Sparse.Tree} (lookup : s.blocks b = some tree) (via : Tag) :
    HasImmediateChildren (tree.map (·.info.path)) via := by
  intro path mem desc
  obtain ⟨item, itemMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pref, neq⟩ := descendant_iff.mp desc
  obtain ⟨suffix, hs⟩ := pref
  cases suffix with
  | nil => exact (neq (by simpa using hs.symm)).elim
  | cons t rest =>
    have pathEq : item.info.path = via ++ t :: rest := hs.symm
    have childPrefix : via ++ [t] <+: item.info.path := ⟨rest, by simp [pathEq]⟩
    have immediate : accessRelation (via ++ [t]) via = .ancestor true := by
      have long : ¬ via ++ [t] <+: via := fun h => by have := h.length_le; simp at this; omega
      have ne : via ++ [t] ≠ via := fun h => long (by rw [h]; exact List.prefix_rfl)
      simp [accessRelation, ne, long]
    refine ⟨via ++ [t], ?_, immediate, childPrefix⟩
    cases rest with
    | nil => exact List.mem_map.mpr ⟨item, itemMem, pathEq⟩
    | cons u rest =>
      have split : item.info.ancestors = via ++ t :: (u :: rest).dropLast := by
        have h := congrArg List.dropLast pathEq
        simpa [Sparse.ItemInfo.path, List.dropLast_append_of_ne_nil] using h
      have layout : s.blocks.layout b = some (tree.map Sparse.Item.info) := by
        simp [Sparse.Blocks.layout, lookup]
      obtain ⟨info, infoMem, tagEq, ancestorsEq⟩ :=
        ((wf.metadata.treeValid _ _ layout).2.2.2 item.info (List.mem_map_of_mem itemMem)).2.2
          via t ((u :: rest).dropLast) split
      obtain ⟨ancestor, ancestorMem, rfl⟩ := List.mem_map.mp infoMem
      exact List.mem_map.mpr ⟨ancestor, ancestorMem, by simp [Sparse.ItemInfo.path, tagEq, ancestorsEq]⟩

private theorem active_initialized {item : Sparse.Item} (valid : item.Valid) {off : Int}
    (active : (item.effective off).permission = .active) :
    (item.effective off).init = .initialized := by
  cases entry : item.entries off with
  | none => exact (valid.defaultValid (by simpa [Sparse.Item.effective, entry] using active)).elim
  | some perm =>
    simpa [Sparse.Item.effective, entry] using valid.initialized off perm entry
      (by simpa [Sparse.Item.effective, entry] using active)

private theorem active_perm {p : LazyPermission} (hi : p.init = .initialized)
    (hp : p.permission = .active) : p = ⟨.initialized, .active⟩ := by
  cases p
  simp_all

/-- The materialized permission when the owned write succeeds. The local
entries are already Active. ReservedIM survives a foreign write. -/
private def written (via : Tag) (node : Node) : LazyPermission :=
  if (accessRelation node.tag via).isLocal || node.perm.permission == .reservedIM then node.perm
  else { node.perm with permission := .disabled }

private def writeNode (via : Tag) (node : Node) : Node :=
  { node with perm := written via node }

private theorem written_init (via : Tag) (node : Node) : (written via node).init = node.perm.init := by
  unfold written
  split <;> rfl

private theorem written_eq_or_disabled (via : Tag) (node : Node) :
    written via node = node.perm ∨ (written via node).permission = .disabled := by
  unfold written
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem written_disabled {via : Tag} {node : Node}
    (disabled : node.perm.permission = .disabled) : written via node = node.perm := by
  unfold written
  split
  · rfl
  · cases node with
    | mk _ _ p => cases p; simp_all

private def writeItemAt (loc : Location) (via : Tag) (item : Sparse.Item) : Sparse.Item :=
  { item with entries := fun off =>
      if off = loc.2 then some (written via (item.project off)) else item.entries off }

private theorem project_written (loc : Location) (via : Tag) (item : Sparse.Item) (off : Int) :
    (writeItemAt loc via item).project off =
      if off = loc.2 then writeNode via (item.project off) else item.project off := by
  by_cases atLoc : off = loc.2 <;>
    simp [writeItemAt, writeNode, Sparse.Item.project, Sparse.Item.effective, atLoc]

private theorem local_shape {s : Sparse.State} (wf : Source.StateWF s) {loc : Location}
    {tree : Sparse.Tree} (lookup : s.blocks loc.1 = some tree)
    (unique : (tree.map (·.info.tag)).Nodup)
    {writer : Sparse.Item} (mem : writer ∈ tree)
    (active : (writer.effective loc.2).permission = .active)
    {item : Sparse.Item} (member : item ∈ tree) (pref : item.info.path <+: writer.info.path) :
    item.effective loc.2 = ⟨.initialized, .active⟩ := by
  have parent := child_or_self unique member mem pref
  exact active_perm (wf.moreInit _ _ lookup item member writer mem parent _
    (active_initialized (wf.items _ _ lookup writer mem) active))
    (wf.moreActive _ _ lookup item member writer mem parent _ active)

private theorem protected_init_local {s : Sparse.State} (wf : Source.StateWF s) {loc : Location}
    {tree : Sparse.Tree} (lookup : s.blocks loc.1 = some tree)
    (unique : (tree.map (·.info.tag)).Nodup)
    {writer : Sparse.Item} (mem : writer ∈ tree) (active : (writer.effective loc.2).permission = .active)
    (children : ∀ item ∈ tree, accessRelation item.info.path writer.info.path = .ancestor true →
      (item.effective loc.2).permission = .disabled)
    {item : Sparse.Item} (member : item ∈ tree)
    (live : protectorActive s.calls item.info.protector = true)
    (init : (item.effective loc.2).init = .initialized) :
    item.info.path <+: writer.info.path := by
  apply Classical.byContradiction
  intro localPath
  have foreignAccess : (accessRelation item.info.path writer.info.path).isLocal = false :=
    Bool.eq_false_iff.mpr (fun h => localPath (local_iff.mp h))
  cases desc : (accessRelation item.info.path writer.info.path).isFromAncestor with
  | false =>
    exact wf.noActiveCousins _ _ lookup item member writer mem
      (cousin_of_foreign foreignAccess desc) _ (Or.inr ⟨Or.inl live, init⟩) active
  | true =>
    obtain ⟨path, pathMem, immediate, prefPath⟩ := immediate_children wf lookup writer.info.path
      item.info.path (List.mem_map_of_mem member) desc
    obtain ⟨child, childMem, rfl⟩ := List.mem_map.mp pathMem
    exact wf.protectedParents _ _ lookup child childMem item member
      (child_or_self unique childMem member prefPath) _ init live (children child childMem immediate)

private theorem write_at_ok {s : Sparse.State} (wf : Source.StateWF s) {loc : Location}
    {tree : Sparse.Tree} (lookup : s.blocks loc.1 = some tree)
    {writer item : Sparse.Item} (member : item ∈ tree)
    (locals : ∀ item ∈ tree, item.info.path <+: writer.info.path →
      item.effective loc.2 = ⟨.initialized, .active⟩)
    (protectedLocal : ∀ item ∈ tree, protectorActive s.calls item.info.protector = true →
      (item.effective loc.2).init = .initialized → item.info.path <+: writer.info.path) :
    writeAt s.calls writer.info.path item loc.2 = some (written writer.info.path (item.project loc.2)) := by
  let rel := accessRelation item.info.path writer.info.path
  let prot := protectorActive s.calls item.info.protector
  change applyAccessPerm .write rel prot (item.effective loc.2) = _
  by_cases near : rel.isLocal = true
  · have perm := locals item member (local_iff.mp near)
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, near, perm, written,
      Sparse.Item.project, rel]
  · have far : rel.isLocal = false := Bool.eq_false_iff.mpr near
    have safe : prot = false ∨ (item.effective loc.2).init = .lazy := by
      cases hp : prot with
      | false => exact Or.inl rfl
      | true =>
        cases hi : (item.effective loc.2).init with
        | lazy => exact Or.inr rfl
        | initialized => exact (near (local_iff.mpr (protectedLocal item member hp hi))).elim
    have im : (item.effective loc.2).permission = .reservedIM → prot = false := by
      intro hp
      cases protector : item.info.protector with
      | none => simp [prot, protector, protectorActive]
      | some _ =>
        exact ((wf.items _ _ lookup item member).reservedIM loc.2 (by simp [protector]) hp).elim
    change applyAccessPerm .write rel prot (item.effective loc.2) = some
      (if rel.isLocal || (item.effective loc.2).permission == .reservedIM then item.effective loc.2
        else { item.effective loc.2 with permission := .disabled })
    cases old : item.effective loc.2 with
    | mk init perm =>
      cases init <;> cases perm <;>
        simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]

private theorem write_tree_ok {s : Sparse.State} {loc : Location} {tree : Sparse.Tree}
    {writer : Sparse.Item}
    (found : tree.find? (fun item => item.info.tag == writer.info.tag) = some writer)
    (run : ∀ item ∈ tree, writeAt s.calls writer.info.path item loc.2 =
      some (written writer.info.path (item.project loc.2))) :
    write tree s.calls ⟨loc, writer.info.tag, 1⟩ = some (tree.map (writeItemAt loc writer.info.path)) := by
  have offsets : (Sparse.Place.mk loc writer.info.tag 1).offsets = [loc.2] := by
    simp [Sparse.Place.offsets, List.range_succ]
  simp only [write, Nat.one_ne_zero, ↓reduceIte, found, offsets]
  have mapRun : ∀ item ∈ tree, writeItem s.calls writer.info.path [loc.2] item =
      some (writeItemAt loc writer.info.path item) := by
    intro item member
    have step := run item member
    simp only [writeItem, List.all_cons, List.all_nil, Bool.and_true, step,
      Option.isSome_some, ↓reduceIte, List.mem_singleton, writeItemAt]
    congr 2
    funext off
    split
    · rename_i h
      subst off
      exact step
    · rfl
  change tree.mapM (writeItem s.calls writer.info.path [loc.2]) = _
  clear found run
  induction tree with
  | nil => rfl
  | cons item rest ih =>
    have runHead := mapRun item List.mem_cons_self
    have runRest := ih (fun a ha => mapRun a (List.mem_cons_of_mem _ ha))
    simp [List.mapM_cons, runHead, runRest]

-- Composition with the old forward permission relation.

private theorem literal_disabled (calls : List CallId) (tree : Tree) (tag : Tag)
    (lp : LazyPermission) (h : lp.permission = .disabled) : IsDisabled calls tree tag lp := by
  obtain ⟨init, perm⟩ := lp
  change perm = .disabled at h
  subst perm
  cases init
  · exact .lazy .disabled
  · exact .initialized

private theorem carry_conflict {calls : List CallId} {old : Tree} {via tag : Tag} {p : Bool}
    (keep : ∀ n ∈ old, protectorActive calls n.protector = true →
      n.perm.init = .initialized → written via n = n.perm)
    (h : PseudoConflicted calls old tag p) :
    PseudoConflicted calls (old.map (writeNode via)) tag p := by
  cases h with
  | conflicted => exact .conflicted
  | cousin n mem rel live perm init =>
    exact .cousin (writeNode via n) (List.mem_map_of_mem mem) rel live
      (by simpa [writeNode, keep n mem live init] using perm)
      (by simpa [writeNode] using (written_init via n).trans init)

private theorem carry_pseudoDisabled {calls : List CallId} {old : Tree} {via tag : Tag}
    {p : Permission}
    (keep : ∀ n ∈ old, protectorActive calls n.protector = true →
      n.perm.init = .initialized → written via n = n.perm)
    (h : PseudoDisabled calls old tag p) :
    PseudoDisabled calls (old.map (writeNode via)) tag p := by
  cases h with
  | disabled => exact .disabled
  | cousin n p mem rel live perm ne =>
    have stayed := keep n mem live (congrArg LazyPermission.init perm)
    exact .cousin (writeNode via n) p (List.mem_map_of_mem mem) rel live
      (by simpa [writeNode, stayed] using perm) ne

private theorem carry_disabled {calls : List CallId} {old : Tree} {via tag witness : Tag}
    (keep : ∀ n ∈ old, protectorActive calls n.protector = true →
      n.perm.init = .initialized → written via n = n.perm)
    (h : DisabledInPractice calls old tag witness) :
    DisabledInPractice calls (old.map (writeNode via)) tag witness := by
  obtain ⟨n, mem, eq, pref, disabled⟩ := h
  refine ⟨writeNode via n, List.mem_map_of_mem mem, eq, pref, ?_⟩
  rcases written_eq_or_disabled via n with stayed | changed
  · change IsDisabled _ _ witness (written via n)
    rw [stayed]
    generalize n.perm = p at disabled ⊢
    cases disabled with
    | initialized => exact .initialized
    | lazy h => exact .lazy (carry_pseudoDisabled keep h)
  · exact literal_disabled _ _ _ _ changed

private theorem related_member {calls : List CallId} {old target : Tree}
    (rel : TreeEqual calls .forwards old target) {n : Node} (mem : n ∈ old) :
    ∃ m ∈ target, m.tag = n.tag := by
  have met : (n.tag, n.protector) ∈ target.map (fun m => (m.tag, m.protector)) :=
    rel.metadata ▸ List.mem_map_of_mem mem
  obtain ⟨m, mm, eq⟩ := List.mem_map.mp met
  exact ⟨m, mm, congrArg Prod.fst eq⟩

private theorem target_writer {calls : List CallId} {old target : Tree} {writer : Node}
    (rel : TreeEqual calls .forwards old target) (mem : writer ∈ old)
    (active : writer.perm = ⟨.initialized, .active⟩)
    (live : protectorActive calls writer.protector = true)
    (localActive : ∀ n ∈ old, n.tag <+: writer.tag → n.perm = ⟨.initialized, .active⟩) :
    ∃ w ∈ target, w.tag = writer.tag ∧ protectorActive calls w.protector = true ∧
      w.perm = ⟨.initialized, .active⟩ := by
  obtain ⟨w, mw, path⟩ := related_member rel mem
  obtain ⟨prot, permissions⟩ := rel.permissions writer mem w mw path.symm
  refine ⟨w, mw, path, prot ▸ live, ?_⟩
  rw [active] at permissions
  generalize w.perm = p at permissions ⊢
  cases permissions with
  | refl => rfl
  | disabledParent _ left _ _ =>
    obtain ⟨n, mn, eq, pref, disabled⟩ := left
    rw [← eq] at pref
    have nActive := localActive n mn pref
    rw [nActive] at disabled
    cases disabled
  | directional _ sim =>
    change OneSidedSim (protectorActive calls writer.protector) .active _ at sim
    cases sim

private theorem prefix_strict_trans {a b c : Tag} (h : a <+: b) (ne : b ≠ a)
    (pref : b <+: c) : c ≠ a := by
  intro eq
  subst c
  exact ne (pref.eq_of_length_le h.length_le)

private theorem descendant_disabled {calls : List CallId} {old target : Tree} {via : Tag}
    (rel : TreeEqual calls .forwards old target)
    (keep : ∀ n ∈ old, protectorActive calls n.protector = true →
      n.perm.init = .initialized → written via n = n.perm)
    {child : Node} (mc : child ∈ old) (hp : child.perm.permission = .disabled)
    {tag : Tag} (pref : child.tag <+: tag) :
    ∃ witness, DisabledInPractice calls (old.map (writeNode via)) tag witness ∧
      DisabledInPractice calls target tag witness := by
  obtain ⟨m, mm, same⟩ := related_member rel mc
  obtain ⟨_, equal⟩ := rel.permissions child mc m mm same.symm
  have sourceDisabled : DisabledInPractice calls old tag child.tag :=
    ⟨child, mc, rfl, pref, literal_disabled _ _ _ _ hp⟩
  have fromChild (disabled : IsDisabled calls target child.tag m.perm) :
      ∃ witness, DisabledInPractice calls (old.map (writeNode via)) tag witness ∧
        DisabledInPractice calls target tag witness :=
    ⟨child.tag, carry_disabled keep sourceDisabled, m, mm, same, pref, same.symm ▸ disabled⟩
  have repack {tree : Tree} {witness : Tag} :
      DisabledInPractice calls tree child.tag witness → DisabledInPractice calls tree tag witness := by
    rintro ⟨node, mem, same, path, disabled⟩
    exact ⟨node, mem, same, path.trans pref, disabled⟩
  generalize child.perm = p at equal hp
  generalize m.perm = q at equal fromChild
  cases equal with
  | refl => exact fromChild (literal_disabled _ _ _ _ hp)
  | pseudo => cases hp
  | postProtector => cases hp
  | pseudoDisabled _ right => exact fromChild (.lazy right)
  | disabledParent witness left right _ =>
    exact ⟨witness, carry_disabled keep (repack left), repack right⟩
  | frozenParent => cases hp
  | directional _ sim => cases sim <;> cases hp

private theorem init_eq {calls : List CallId} {old target : Tree} {tag : Tag}
    {prot : Option Protector} {p q : LazyPermission}
    (rel : PermEqUpTo calls old target tag prot .forwards p q) : p.init = q.init := by
  cases rel <;> first | rfl | assumption

/-- Precomposition for the protected write. Descendants share a disabled
ancestor. A changed cousin is pseudo-disabled by the protected writer in the
target. The witnesses for unchanged entries survive the write. -/
private theorem compose_written {calls : List CallId} {old target : Tree} {writer : Node}
    (leaf : TreeEqual calls .forwards (old.map (writeNode writer.tag)) old)
    (related : TreeEqual calls .forwards old target) (writerMem : writer ∈ old)
    (writerLive : protectorActive calls writer.protector = true)
    (shape : WriteShape calls old writer.tag)
    (children : HasImmediateChildren (old.map Node.tag) writer.tag)
    (protectedLocal : ∀ n ∈ old, protectorActive calls n.protector = true →
      n.perm.init = .initialized → n.tag <+: writer.tag) :
    TreeEqual calls .forwards (old.map (writeNode writer.tag)) target := by
  let via := writer.tag
  have localActive : ∀ n ∈ old, n.tag <+: via → n.perm = ⟨.initialized, .active⟩ := by
    intro n mem pref
    have localAccess := local_iff.mpr pref
    have h := shape n mem
    cases hr : accessRelation n.tag via <;> simp_all [via, Relation.isLocal]
  have keep : ∀ n ∈ old, protectorActive calls n.protector = true →
      n.perm.init = .initialized → written via n = n.perm := by
    intro n mem prot init
    have localAccess := local_iff.mpr (protectedLocal n mem prot init)
    simp [written, via, localAccess]
  obtain ⟨w, mw, wTag, wLive, wPerm⟩ := target_writer related writerMem
    (localActive writer writerMem List.prefix_rfl) writerLive localActive
  refine ⟨?_, ?_⟩
  · exact leaf.metadata.trans related.metadata
  · intro out mout b mb same
    obtain ⟨n, mn, rfl⟩ := List.mem_map.mp mout
    change n.tag = b.tag at same
    obtain ⟨sameProt, eq⟩ := related.permissions n mn b mb same
    refine ⟨sameProt, ?_⟩
    change PermEqUpTo calls (old.map (writeNode via)) target n.tag n.protector .forwards
      (written via n) b.perm
    by_cases desc : (accessRelation n.tag via).isFromAncestor = true
    · obtain ⟨child, mc, immediate, prefPath⟩ :=
        children n.tag (List.mem_map_of_mem mn) desc
      obtain ⟨c, cm, rfl⟩ := List.mem_map.mp mc
      have h := shape c cm
      change accessRelation c.tag writer.tag = .ancestor true at immediate
      rw [immediate] at h
      obtain ⟨witness, left, right⟩ := descendant_disabled related keep cm h prefPath
      exact .disabledParent witness left right ((written_init via n).trans (init_eq eq))
    have noFrozen : ∀ witness, ¬ FrozenInPractice old n.tag witness := by
      rintro witness ⟨f, mf, eq, pref, frozen⟩
      rw [← eq] at pref
      have notLocal : (accessRelation f.tag via).isLocal = false := by
        apply Bool.eq_false_iff.mpr
        intro localAccess
        have := localActive f mf (local_iff.mp localAccess)
        rw [frozen] at this
        cases this
      by_cases fd : (accessRelation f.tag via).isFromAncestor = true
      · obtain ⟨path, ne⟩ := descendant_iff.mp fd
        exact desc (descendant_iff.mpr ⟨path.trans pref, prefix_strict_trans path ne pref⟩)
      · have cousin := cousin_of_foreign notLocal (Bool.eq_false_iff.mpr fd)
        have h := shape f mf
        change accessRelation f.tag writer.tag = .cousin at cousin
        rw [cousin, frozen] at h
        cases h
    by_cases stayed : written via n = n.perm
    · rw [stayed]
      generalize n.perm = p at eq ⊢
      generalize b.perm = q at eq ⊢
      cases eq with
      | refl => exact .refl _
      | pseudo init active left right => exact .pseudo init active (carry_conflict keep left) right
      | postProtector init p q inactive => exact .postProtector init p q inactive
      | pseudoDisabled left right => exact .pseudoDisabled (carry_pseudoDisabled keep left) right
      | disabledParent witness left right init =>
        exact .disabledParent witness (carry_disabled keep left) right init
      | frozenParent witness _ _ _ left => exact (noFrozen witness left).elim
      | directional init sim => exact .directional init sim
    · have far : (accessRelation n.tag via).isLocal = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact stayed (by simp [written, h])
      have cousin := cousin_of_foreign far (Bool.eq_false_iff.mpr desc)
      have notDisabled : n.perm.permission ≠ .disabled := fun h => stayed (written_disabled h)
      have notIm : n.perm.permission ≠ .reservedIM := by
        intro h
        exact stayed (by simp [written, h])
      have lazyInit : n.perm.init = .lazy := by
        have h := shape n mn
        change accessRelation n.tag writer.tag = .cousin at cousin
        rw [cousin] at h
        cases hp : n.perm.permission <;> simp_all
      have newPerm : written via n = ⟨.lazy, .disabled⟩ := by
        simp [written, far, notIm, lazyInit]
      have targetDisabled (q : Permission) (ne : q ≠ .reservedIM) :
          PseudoDisabled calls target n.tag q :=
        .cousin w q mw (wTag.symm ▸ cousin_symm cousin) wLive wPerm ne
      rw [newPerm]
      generalize n.perm = p at eq lazyInit notIm
      generalize b.perm = q at eq ⊢
      cases eq with
      | refl p =>
        cases p with
        | mk i p =>
          change i = .lazy at lazyInit
          subst i
          exact .pseudoDisabled .disabled (targetDisabled p notIm)
      | pseudo i _ _ _ | postProtector i _ _ _ =>
        change i = .lazy at lazyInit
        subst i
        exact .pseudoDisabled .disabled (targetDisabled _ (by simp))
      | pseudoDisabled _ right => exact .pseudoDisabled .disabled right
      | disabledParent witness left right init =>
        exact .disabledParent witness (carry_disabled keep left) right (lazyInit.symm.trans init)
      | frozenParent witness _ _ _ left => exact (noFrozen witness left).elim
      | directional i sim =>
        change i = .lazy at lazyInit
        subst i
        cases sim <;> exact .pseudoDisabled .disabled (targetDisabled _ (by simp))

-- The sparse allocation update and its source-state invariants.

private theorem writer_found {tree : Sparse.Tree} (unique : (tree.map (·.info.tag)).Nodup)
    {writer : Sparse.Item} (mem : writer ∈ tree) :
    tree.find? (fun item => item.info.tag == writer.info.tag) = some writer := by
  cases h : tree.find? (fun item => item.info.tag == writer.info.tag) with
  | none => exact (List.find?_eq_none.mp h writer mem (by simp)).elim
  | some item =>
    congr 1
    exact mem_of_same_tag unique (List.mem_of_find?_eq_some h) mem
      (by simpa using List.find?_some h)

private theorem write_shape {s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {loc : Location}
    (wf : Source.StateWF s) (owned : ProtectedScalar view owners s call tag loc)
    {tree : Sparse.Tree} (lookup : s.blocks loc.1 = some tree) {writer : Sparse.Item}
    (path : writer.info.path = tag)
    (locals : ∀ item ∈ tree, item.info.path <+: writer.info.path →
      item.effective loc.2 = ⟨.initialized, .active⟩) :
    WriteShape s.calls (tree.map (Sparse.Item.project loc.2)) writer.info.path := by
  intro n mem
  obtain ⟨item, mi, rfl⟩ := List.mem_map.mp mem
  change (match accessRelation item.info.path writer.info.path with
    | .self | .descendant _ => item.effective loc.2 = ⟨.initialized, .active⟩
    | .ancestor true => (item.effective loc.2).permission = .disabled
    | .ancestor false => True
    | .cousin => match (item.effective loc.2).permission with
      | .disabled => True
      | .reservedIM => protectorActive s.calls item.info.protector = false
      | _ => (item.effective loc.2).init = .lazy)
  cases r : accessRelation item.info.path writer.info.path with
  | self => exact locals item mi (local_iff.mp (by simp [r, Relation.isLocal]))
  | descendant _ => exact locals item mi (local_iff.mp (by simp [r, Relation.isLocal]))
  | ancestor immediate =>
    cases immediate
    · trivial
    · exact owned.childrenDisabled tree lookup item mi (path ▸ r)
  | cousin =>
    have h := owned.cousins tree lookup item mi (path ▸ r)
    cases p : (item.effective loc.2).permission with
    | reservedIM =>
      cases prot : item.info.protector with
      | none => rfl
      | some _ => exact ((wf.items _ _ lookup item mi).reservedIM loc.2 (by simp [prot]) p).elim
    | disabled => trivial
    | reserved _ | active | frozen => simpa [p] using h

private theorem store_domain {s : Sparse.State} {loc : Location}
    (allocated : (s.heap loc).isSome = true) (l : Location) :
    (storeZero s.heap loc l).isSome = (s.heap l).isSome := by
  by_cases h : l = loc
  · subst l
    simp [storeZero, allocated]
  · simp [storeZero, h]

private theorem written_item_valid {loc : Location} {via : Tag} {item : Sparse.Item}
    (valid : item.Valid) : (writeItemAt loc via item).Valid := by
  obtain ⟨support, hs⟩ := valid.finite
  refine ⟨⟨loc.2 :: support, ?_⟩, valid.defaultValid, ?_, ?_, ?_⟩
  · intro off present
    by_cases atLoc : off = loc.2
    · simp [atLoc]
    · exact List.mem_cons_of_mem _ (hs off (by simpa [writeItemAt, atLoc] using present))
  · intro off prot
    have h := valid.reservedIM off prot
    by_cases atLoc : off = loc.2
    · subst off
      simp only [Sparse.Item.effective, writeItemAt, ↓reduceIte, Option.getD_some]
      rcases written_eq_or_disabled via (item.project loc.2) with eq | eq
      · rw [eq]
        exact h
      · rw [eq]
        simp
    · simpa [writeItemAt, Sparse.Item.effective, atLoc] using h
  · intro off perm entry
    by_cases atLoc : off = loc.2
    · subst off
      have eq : written via (item.project loc.2) = perm := by simpa [writeItemAt] using entry
      subst perm
      rcases written_eq_or_disabled via (item.project loc.2) with eq | eq
      · rw [eq]
        exact active_initialized valid
      · intro active
        simp [eq] at active
    · exact valid.initialized off perm (by simpa [writeItemAt, atLoc] using entry)
  · intro off perm entry default
    by_cases atLoc : off = loc.2
    · subst off
      have eq : written via (item.project loc.2) = perm := by simpa [writeItemAt] using entry
      subst perm
      rcases written_eq_or_disabled via (item.project loc.2) with eq | eq
      · rw [eq]
        change Sparse.permissionReaches item.info.defaultPerm (item.effective loc.2).permission
        cases h : item.entries loc.2 with
        | none =>
          change Sparse.permissionReaches item.info.defaultPerm (item.effective loc.2).permission
          rw [Sparse.Item.effective, h]
          cases item.info.defaultPerm with
          | reserved b => cases b <;> trivial
          | reservedIM | active | frozen | disabled => trivial
        | some p => simpa [Sparse.Item.effective, h] using valid.reachable _ p h default
      · rw [eq]
        change Sparse.permissionReaches item.info.defaultPerm .disabled
        cases item.info.defaultPerm with
        | reserved b => cases b <;> trivial
        | reservedIM | active | frozen | disabled => trivial
    · exact valid.reachable off perm (by simpa [writeItemAt, atLoc] using entry) default

private theorem active_local {s : Sparse.State} {loc : Location} {tree : Sparse.Tree}
    (wf : Source.StateWF s) (lookup : s.blocks loc.1 = some tree)
    (unique : (tree.map (·.info.tag)).Nodup) {writer : Sparse.Item} (mw : writer ∈ tree)
    (writerActive : (writer.effective loc.2).permission = .active)
    (children : ∀ item ∈ tree, accessRelation item.info.path writer.info.path = .ancestor true →
      (item.effective loc.2).permission = .disabled)
    {item : Sparse.Item} (mi : item ∈ tree) (active : (item.effective loc.2).permission = .active) :
    item.info.path <+: writer.info.path := by
  apply Classical.byContradiction
  intro notLocal
  have far : (accessRelation item.info.path writer.info.path).isLocal = false :=
    Bool.eq_false_iff.mpr (fun h => notLocal (local_iff.mp h))
  cases desc : (accessRelation item.info.path writer.info.path).isFromAncestor with
  | false =>
    exact wf.noActiveCousins _ _ lookup item mi writer mw
      (cousin_of_foreign far desc) _ (Or.inl active) writerActive
  | true =>
    obtain ⟨path, mem, immediate, pref⟩ := immediate_children wf lookup writer.info.path
      item.info.path (List.mem_map_of_mem mi) desc
    obtain ⟨child, mc, rfl⟩ := List.mem_map.mp mem
    have h := wf.moreActive _ _ lookup child mc item mi (child_or_self unique mc mi pref) _ active
    rw [children child mc immediate] at h
    cases h

private def storedState (s : Sparse.State) (loc : Location) (via : Tag) (tree : Sparse.Tree) :
    Sparse.State :=
  { s with
    heap := storeZero s.heap loc
    blocks := replaceBlock s.blocks loc.1 (tree.map (writeItemAt loc via)) }

private theorem written_wf {s : Sparse.State} {loc : Location} {tree : Sparse.Tree} {via : Tag}
    (wf : Source.StateWF s) (lookup : s.blocks loc.1 = some tree)
    (allocated : (s.heap loc).isSome = true)
    (keepsActive : ∀ item ∈ tree, (item.effective loc.2).permission = .active →
      written via (item.project loc.2) = item.effective loc.2)
    (protectedActive : ∀ item ∈ tree, protectorActive s.calls item.info.protector = true →
      (item.effective loc.2).init = .initialized → (item.effective loc.2).permission = .active) :
    Source.StateWF (storedState s loc via tree) := by
  let next := storedState s loc via tree
  have sameLayout : next.blocks.layout = s.blocks.layout := by
    funext b
    by_cases h : b = loc.1
    · subst b
      simp [next, storedState, replaceBlock, Sparse.Blocks.layout, lookup, List.map_map, Function.comp_def, writeItemAt]
    · simp [next, storedState, replaceBlock, Sparse.Blocks.layout, h]
  have none_iff (l : Location) : next.heap l = none ↔ s.heap l = none := by
    have h := store_domain allocated l
    change (next.heap l).isSome = (s.heap l).isSome at h
    simp only [← Option.not_isSome_iff_eq_none, h]
  have finite : Sparse.FiniteSupport next.heap := by
    obtain ⟨keys, hs⟩ := wf.metadata.heapFinite
    exact ⟨keys, fun l h => hs l (mt (none_iff l).mpr h)⟩
  have validMetadata : Sparse.MetadataValid next.blocks.layout next.heap next.calls next.nextTag next.nextCall := by
    rw [sameLayout]
    exact { wf.metadata with
      heapFinite := finite
      sameBlocks := fun b => (wf.metadata.sameBlocks b).trans
        ⟨fun ⟨off, h⟩ => ⟨off, mt (none_iff (b, off)).mp h⟩,
          fun ⟨off, h⟩ => ⟨off, mt (none_iff (b, off)).mpr h⟩⟩ }
  have exactHeap (b : Block) (item : Sparse.Item) :
      Source.rootHeap s b item → Source.rootHeap next b item := by
    intro h off
    have hh := h off
    cases entry : item.entries off with
    | none => simpa [Source.rootHeap, entry, none_iff] using hh
    | some p =>
      cases p with
      | mk init perm =>
        cases init <;> cases perm <;> simp [entry, none_iff] at hh ⊢ <;> exact hh
  have old_or_disabled (item : Sparse.Item) (off : Int) :
      (writeItemAt loc via item).effective off = item.effective off ∨
        ((writeItemAt loc via item).effective off).permission = .disabled := by
    have h := congrArg Node.perm (project_written loc via item off)
    by_cases eq : off = loc.2
    · have hp : (writeItemAt loc via item).effective off = written via (item.project off) := by
        simpa [eq, Sparse.Item.project, writeNode] using h
      rw [hp]
      exact written_eq_or_disabled _ _
    · exact Or.inl (by simpa [eq, Sparse.Item.project] using h)
  have sameInit (item : Sparse.Item) (off : Int) :
      ((writeItemAt loc via item).effective off).init = (item.effective off).init := by
    have h := congrArg (fun n => n.perm.init) (project_written loc via item off)
    by_cases eq : off = loc.2 <;> simpa [eq, Sparse.Item.project, writeNode, written_init] using h
  have block_cases {b : Block} {out : Sparse.Tree} (hb : next.blocks b = some out) :
      (b = loc.1 ∧ out = tree.map (writeItemAt loc via)) ∨
      (b ≠ loc.1 ∧ s.blocks b = some out) := by
    by_cases h : b = loc.1
    · exact Or.inl ⟨h, by simpa [next, storedState, replaceBlock, h] using hb.symm⟩
    · exact Or.inr ⟨h, by simpa [next, storedState, replaceBlock, h] using hb⟩
  have layout : s.blocks.layout loc.1 = some (tree.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, lookup]
  have unique : (tree.map (·.info.tag)).Nodup := by
    simpa [List.map_map, Function.comp_def] using (wf.metadata.treeValid _ _ layout).2.1
  have parent_of {a b : Sparse.Item} (ma : a ∈ tree) (mb : b ∈ tree) (h : Source.childOrSelf (writeItemAt loc via a)
      (writeItemAt loc via b)) : Source.childOrSelf a b := by
    rcases h with eq | mem
    · have same := congrArg (fun item : Sparse.Item => item.info.tag) eq
      exact Or.inl (mem_of_same_tag unique ma mb same)
    · exact Or.inr mem
  change Source.StateWF next
  refine {
    metadata := validMetadata
    items := ?_
    roots := ?_
    moreInit := ?_
    moreActive := ?_
    protectedParents := ?_
    noActiveCousins := ?_ }
  · intro b out hb item mem
    rcases block_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨old, mo, rfl⟩ := List.mem_map.mp mem
      exact written_item_valid (wf.items _ _ lookup old mo)
    · exact wf.items _ _ old item mem
  · intro b out hb root mem noAncestors
    rcases block_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨item, mi, rfl⟩ := List.mem_map.mp mem
      have rootHeap := wf.roots _ _ lookup item mi noAncestors
      have entry : item.entries loc.2 = some ⟨.initialized, .active⟩ := by
        have spec := rootHeap loc.2
        obtain ⟨v, value⟩ := Option.isSome_iff_exists.mp allocated
        cases he : item.entries loc.2 with
        | none => simp [he, value] at spec
        | some p =>
          cases p with
          | mk init perm => cases init <;> cases perm <;> simp_all
      have active : (item.effective loc.2).permission = .active := by
        simp [Sparse.Item.effective, entry]
      have entries : (writeItemAt loc via item).entries = item.entries := by
        funext off
        by_cases h : off = loc.2
        · subst off
          simp [writeItemAt, keepsActive item mi active, Sparse.Item.effective, entry]
        · simp [writeItemAt, h]
      intro off
      simpa only [Source.rootHeap, entries] using exactHeap loc.1 item rootHeap off
    · exact exactHeap b root (wf.roots _ _ old root mem noAncestors)
  · intro b out hb a ma c mc parent off init
    rcases block_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [sameInit] at init ⊢
      exact wf.moreInit _ _ lookup a ha c hc (parent_of ha hc parent) off init
    · exact wf.moreInit _ _ old a ma c mc parent off init
  · intro b out hb a ma c mc parent off active
    rcases block_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      have h' := congrArg (fun n => n.perm.permission) (project_written loc via a off)
      have oldActive : (c.effective off).permission = .active := by
        rcases old_or_disabled c off with eq | eq
        · rwa [eq] at active
        · rw [eq] at active
          cases active
      have parentActive := wf.moreActive _ _ lookup a ha c hc (parent_of ha hc parent) off oldActive
      by_cases eq : off = loc.2
      · subst off
        have effective : (writeItemAt loc via a).effective loc.2 = written via (a.project loc.2) := by
          simp [writeItemAt, Sparse.Item.effective]
        rw [effective, keepsActive a ha parentActive]
        exact parentActive
      · rwa [show ((writeItemAt loc via a).effective off).permission = (a.effective off).permission from
            by simpa [eq, Sparse.Item.project] using h']
    · exact wf.moreActive _ _ old a ma c mc parent off active
  · intro b out hb a ma c mc parent off init live
    rcases block_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [sameInit] at init
      have h := congrArg (fun n => n.perm.permission) (project_written loc via a off)
      by_cases eq : off = loc.2
      · subst off
        have pa := wf.moreActive _ _ lookup a ha c hc (parent_of ha hc parent) _
          (protectedActive c hc live init)
        have effective : (writeItemAt loc via a).effective loc.2 = written via (a.project loc.2) := by
          simp [writeItemAt, Sparse.Item.effective]
        rw [effective, keepsActive a ha pa, pa]
        simp
      · have ne := wf.protectedParents _ _ lookup a ha c hc (parent_of ha hc parent) off init live
        rwa [show ((writeItemAt loc via a).effective off).permission = (a.effective off).permission from
            by simpa [eq, Sparse.Item.project] using h]
    · exact wf.protectedParents _ _ old a ma c mc parent off init live
  · intro b out hb a ma c mc cousin off init active
    rcases block_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      have oldActive : (c.effective off).permission = .active := by
        rcases old_or_disabled c off with eq | eq
        · rwa [eq] at active
        · rw [eq] at active
          cases active
      have oldInit : Source.activeOrProtectedInit s.calls a off := by
        rcases old_or_disabled a off with eq | eq
        · change Source.activeOrProtectedInit s.calls (writeItemAt loc via a) off at init
          simp only [Source.activeOrProtectedInit, eq] at init
          exact init
        · change Source.activeOrProtectedInit s.calls (writeItemAt loc via a) off at init
          have facts : protectorActive s.calls a.info.protector = true ∧
              (a.effective off).init = .initialized := by
            simp [Source.activeOrProtectedInit, eq, sameInit] at init
            exact init
          exact Or.inr ⟨Or.inl facts.1, facts.2⟩
      exact wf.noActiveCousins _ _ lookup a ha c hc cousin off oldInit oldActive
    · exact wf.noActiveCousins _ _ old a ma c mc cousin off init active

private theorem stored_retag {s : Sparse.State} {call : CallId} {tag : Tag} {loc : Location}
    {tree : Sparse.Tree} {writer : Sparse.Item}
    (retag : ActivatedRetag s call tag loc) (lookup : s.blocks loc.1 = some tree)
    (member : writer ∈ tree) (path : writer.info.path = tag)
    (prot : writer.info.protector = some ⟨call, .strong⟩)
    (active : (writer.effective loc.2).permission = .active) :
    ActivatedRetag (storedState s loc writer.info.path tree) call tag loc := by
  refine ⟨?_, ?_⟩
  · refine ⟨tree.map (writeItemAt loc writer.info.path), writeItemAt loc writer.info.path writer,
      by simp [storedState, replaceBlock], List.mem_map_of_mem member, path, prot, ?_⟩
    have h := congrArg (fun n => n.perm.permission) (project_written loc writer.info.path writer loc.2)
    simpa [Sparse.Item.project, writeNode, written, accessRelation, Relation.isLocal, active] using h
  · intro b out lookup' item mem off protects initialized
    by_cases block : b = loc.1
    · subst b
      have same : tree.map (writeItemAt loc writer.info.path) = out := by
        simpa [storedState, replaceBlock] using lookup'
      subst out
      obtain ⟨old, mo, rfl⟩ := List.mem_map.mp mem
      have hi := congrArg (fun n => n.perm.init) (project_written loc writer.info.path old off)
      have init : (old.effective off).init = .initialized := by
        by_cases offset : off = loc.2 <;>
          exact (by
            have eq : ((writeItemAt loc writer.info.path old).effective off).init = (old.effective off).init := by
              simpa [offset, Sparse.Item.project, writeNode, written_init] using hi
            exact eq.symm.trans initialized)
      exact retag.footprint loc.1 tree lookup old mo off protects init
    · have hb : s.blocks b = some out := by simpa [storedState, replaceBlock, block] using lookup'
      exact retag.footprint b out hb item mem off protects initialized

private theorem stored_blocks {s t : Sparse.State} {loc : Location} {tree : Sparse.Tree}
    {writer : Sparse.Item} (lookup : s.blocks loc.1 = some tree)
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (compose : ∀ targetTree, SparseTreeEqual s.calls .forwards tree targetTree →
      SparseTreeEqual s.calls .forwards (tree.map (writeItemAt loc writer.info.path)) targetTree) :
    BlocksEqual s.calls (storedState s loc writer.info.path tree).blocks t.blocks := by
  intro b
  have old := related b
  by_cases hb : b = loc.1
  · subst b
    rw [lookup] at old
    simp only [storedState, replaceBlock, ↓reduceIte]
    cases ht : t.blocks loc.1 with
    | none => simp [BlockEqual, ht] at old
    | some targetTree =>
      change SparseTreeEqual s.calls .forwards (tree.map (writeItemAt loc writer.info.path)) targetTree
      exact compose targetTree (by simpa [BlockEqual, ht] using old)
  · simpa [storedState, replaceBlock, hb] using old

theorem store_protected_zero {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc : Location} {via : Sparse.NumericTag}
    (related : StateRel scalarRel view owners target source) (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) (owned : ProtectedScalar view owners source call tag loc)
    (numeric : tag.getLast? = some via) (body : Source.Expr) :
    ∃ source',
      Source.Steps PrefixHead 2 (.letE none (.write (.place ⟨loc, via, 1⟩) (.val [.integer 0])) body)
        source body source' ∧
      StateRel scalarRel view owners target source' ∧ Source.StateWF source' ∧
      ActivatedRetag source' call tag loc ∧ source'.heap = storeZero source.heap loc ∧
      (∀ b, b ≠ loc.1 → source'.blocks b = source.blocks b) := by
  obtain ⟨tree, writer, lookup, member, path, prot, active⟩ := retag.active
  have tagEq : writer.info.tag = via := by
    simpa [← path, Sparse.ItemInfo.path] using numeric
  subst via
  have layout : source.blocks.layout loc.1 = some (tree.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, lookup]
  have unique : (tree.map (·.info.tag)).Nodup := by
    simpa [List.map_map, Function.comp_def] using (wf.metadata.treeValid _ _ layout).2.1
  have live : call ∈ source.calls := related.calls.symm ▸ related.live call _ owned.owned
  have writerLive : protectorActive source.calls writer.info.protector = true := by
    simp [prot, protectorActive, live]
  have children := immediate_children wf lookup writer.info.path
  have disabled : ∀ item ∈ tree, accessRelation item.info.path writer.info.path = .ancestor true →
      (item.effective loc.2).permission = .disabled :=
    fun item mem rel => owned.childrenDisabled tree lookup item mem (path ▸ rel)
  have locals := fun item mem => local_shape wf lookup unique member active (item := item) mem
  have protectedLocal := fun item mem =>
    protected_init_local wf lookup unique member active disabled (item := item) mem
  have shape := write_shape wf owned lookup path locals
  have found := writer_found unique member
  have run := write_tree_ok (loc := loc) (s := source) found
    (fun item mem => write_at_ok wf lookup (writer := writer) mem locals protectedLocal)
  have localRelation := sparseTreeEqual_after_source_write Nat.one_ne_zero found unique writerLive
    children (step := run) (by
      intro off hoff
      have ho : off = loc.2 := by simpa [Sparse.Place.offsets, List.range_succ] using hoff
      subst off
      exact shape)
  let next := storedState source loc writer.info.path tree
  have compose (targetTree : Sparse.Tree) (related : SparseTreeEqual source.calls .forwards tree targetTree) :
      SparseTreeEqual source.calls .forwards (tree.map (writeItemAt loc writer.info.path)) targetTree := by
    intro off
    by_cases point : off = loc.2
    · subst off
      have updated : (tree.map (writeItemAt loc writer.info.path)).map (Sparse.Item.project loc.2) =
          (tree.map (Sparse.Item.project loc.2)).map (writeNode writer.info.path) := by
        simp only [List.map_map, Function.comp_def]
        exact List.map_congr_left (fun item _ => by simpa using project_written loc writer.info.path item loc.2)
      rw [updated]
      have leaf := localRelation loc.2
      rw [updated] at leaf
      apply compose_written leaf (related loc.2) (writer := writer.project loc.2)
        (List.mem_map_of_mem member) writerLive shape
      · simpa [List.map_map, Function.comp_def, Sparse.Item.project] using children
      · intro n mn hp hi
        obtain ⟨item, mi, rfl⟩ := List.mem_map.mp mn
        exact protectedLocal item mi hp hi
    · have same : (tree.map (writeItemAt loc writer.info.path)).map (Sparse.Item.project off) =
          tree.map (Sparse.Item.project off) := by
        simp only [List.map_map, Function.comp_def]
        exact List.map_congr_left (fun item _ => by
          simpa [point] using project_written loc writer.info.path item off)
      rw [same]
      exact related off
  refine ⟨next, ?_, ?_, ?_, stored_retag retag lookup member path prot active, rfl,
    fun b different => by simp [next, storedState, replaceBlock, different]⟩
  · refine ⟨.letE none (.val [.poison]) body, next, ?_, body, next, ?_, rfl, rfl⟩
    · exact ⟨[.letRhs none body], _, _, rfl, rfl, .headImpure
        (.writeBS owned.allocated) (.writeIS lookup run)⟩
    · exact ⟨[], _, _, rfl, rfl, .letPS rfl⟩
  · refine ⟨fun l => (store_domain owned.allocated l).trans (related.heapDomain l),
      stored_blocks lookup related.blocks compose,
      related.nextTag, related.nextCall, related.calls, ?_, related.live, related.uniqueOwner⟩
    intro l present
    by_cases eq : l = loc
    · subst l
      exact Or.inr (Or.inr ⟨call, tag, [(tag, loc)], owned.uniqueActive, owned.owned, by simp⟩)
    · simpa [next, storedState, storeZero, eq, PublicAt] using related.heap l present
  · apply written_wf wf lookup owned.allocated
    · intro item mi ha
      have hp := local_iff.mpr (active_local wf lookup unique member active disabled mi ha)
      simp [written, Sparse.Item.project, hp]
    · intro item mi hp hi
      have h := locals item mi (protectedLocal item mi hp hi)
      rw [h]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Write
