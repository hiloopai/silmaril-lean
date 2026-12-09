module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

private theorem cousin_iff {a b : Tag} :
    accessRelation a b = .cousin ↔ ¬ a <+: b ∧ ¬ b <+: a := by
  by_cases eq : a = b
  · subst b
    simp [accessRelation]
  simp only [accessRelation, eq, List.isPrefixOf_iff_prefix]
  by_cases ab : a <+: b <;> by_cases ba : b <+: a <;> simp [ab, ba]

private theorem prefixes_comparable {a b c : Tag} (ha : a <+: c) (hb : b <+: c) :
    a <+: b ∨ b <+: a := by
  induction c generalizing a b with
  | nil => simp_all
  | cons head tail ih =>
    rcases List.prefix_cons_iff.mp ha with rfl | ⟨a', rfl, ha'⟩
    · simp
    rcases List.prefix_cons_iff.mp hb with rfl | ⟨b', rfl, hb'⟩
    · simp
    simpa using ih ha' hb'

private theorem active_filter {calls : List CallId} {call : CallId} {p : Option Protector} :
    protectorActive (calls.filter (· != call)) p = true ↔
      protectorActive calls p = true ∧ p.map Protector.call ≠ some call := by
  cases p <;> simp [protectorActive]

private theorem init_eq {calls : List CallId} {a b : Tree} {tag : Tag} {p : Option Protector}
    {l r : LazyPermission} (rel : PermEqUpTo calls a b tag p .forwards l r) :
    l.init = r.init := by
  cases rel <;> first | rfl | assumption

private theorem disabled_not_im {calls : List CallId} {tree : Tree} {tag : Tag}
    {perm : LazyPermission} (h : IsDisabled calls tree tag perm) :
    perm.permission ≠ .reservedIM := by
  cases h with
  | initialized => simp
  | lazy h => cases h <;> first | assumption | simp

private theorem isDisabled_of_permission {calls : List CallId} {tree : Tree} {tag : Tag}
    {perm : LazyPermission} (h : perm.permission = .disabled) :
    IsDisabled calls tree tag perm := by
  obtain ⟨init, p⟩ := perm
  change p = .disabled at h
  subst p
  cases init
  · exact .lazy .disabled
  · exact .initialized

private theorem not_disabled_active {calls : List CallId} {tree : Tree} {tag : Tag} :
    ¬ IsDisabled calls tree tag ⟨.initialized, .active⟩ := by
  intro h
  cases h

private theorem matching_members {a b : Tree}
    (metadata : a.map (fun n => (n.tag, n.protector)) = b.map (fun n => (n.tag, n.protector)))
    {n : Node} (mem : n ∈ b) : ∃ m ∈ a, m.tag = n.tag := by
  have pair := List.mem_map_of_mem (f := fun n : Node => (n.tag, n.protector)) mem
  rw [← metadata] at pair
  obtain ⟨m, hm, eq⟩ := List.mem_map.mp pair
  exact ⟨m, hm, congrArg Prod.fst eq⟩

private theorem target_local {calls : List CallId} {source target : Tree} {call : CallId}
    {writer : Option Tag} (rel : TreeEqual calls .forwards source target)
    (shape : ActivatedExit source calls call writer) :
    ∀ via ∈ writer, ∀ node ∈ target, node.tag <+: via →
      node.perm = ⟨.initialized, .active⟩ := by
  intro via hv node hn pref
  obtain ⟨pre, hp, same⟩ := matching_members rel.metadata hn
  obtain ⟨_, perms⟩ := rel.permissions pre hp node hn same
  have act := shape.localActive via hv pre hp (same ▸ pref)
  rw [act] at perms
  generalize node.perm = perm at perms ⊢
  cases perms with
  | refl => rfl
  | disabledParent tag disabled _ _ =>
    obtain ⟨w, hw, witnessTag, prefW, status⟩ := disabled
    have prefSource : pre.tag <+: via := same ▸ pref
    rw [shape.localActive via hv w hw (witnessTag ▸ prefW.trans prefSource)] at status
    exact (not_disabled_active status).elim
  | directional _ direction => cases direction

private theorem target_cousins {calls : List CallId} {source target : Tree} {call : CallId}
    {writer : Option Tag} (rel : TreeEqual calls .forwards source target)
    (shape : ActivatedExit source calls call writer) :
    ∀ via ∈ writer, ∀ node ∈ target, accessRelation node.tag via = .cousin →
      node.perm.init = .initialized → protectorActive calls node.protector = false := by
  intro via hv node hn cousin initialized
  obtain ⟨pre, hp, same⟩ := matching_members rel.metadata hn
  obtain ⟨prot, perms⟩ := rel.permissions pre hp node hn same
  rw [← prot]
  exact shape.noProtectedCousin via hv pre hp (same ▸ cousin) ((init_eq perms).trans initialized)

private theorem snapshot_congr {source target : Tree} {call : CallId}
    (metadata : source.map (fun n => (n.tag, n.protector)) =
      target.map (fun n => (n.tag, n.protector)))
    (same : ∀ a ∈ source, ∀ b ∈ target, a.tag = b.tag →
      a.perm.init = b.perm.init ∧
      (a.protector.map Protector.call = some call → a.perm.init = .initialized →
        (a.perm.permission = .active ↔ b.perm.permission = .active))) :
    source.protectorEndAccesses call = target.protectorEndAccesses call := by
  induction source generalizing target with
  | nil => cases target <;> simp_all [Tree.protectorEndAccesses]
  | cons a as ih =>
    cases target with
    | nil => simp at metadata
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at metadata
      obtain ⟨⟨tag, prot⟩, rest⟩ := metadata
      obtain ⟨init, active⟩ := same a (by simp) b (by simp) tag
      have tails := ih rest (fun x hx y hy => same x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy))
      simp only [Tree.protectorEndAccesses, List.filterMap_cons] at tails ⊢
      rw [tails, tag, ← prot, ← init]
      by_cases owner : a.protector.map Protector.call = some call
      · by_cases initialized : a.perm.init = .initialized
        · have eq := active owner initialized
          by_cases act : a.perm.permission = .active
          · simp [owner, initialized, act, eq.mp act]
          · have bNot : b.perm.permission ≠ .active := fun hb => act (eq.mpr hb)
            simp [owner, initialized, act, bNot]
        · simp [owner, initialized]
      · simp [owner]

private theorem snapshot_entry {tree : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (shape : ActivatedExit tree calls call writer) {node : Node}
    (mem : node ∈ tree) (owner : node.protector.map Protector.call = some call)
    (init : node.perm.init = .initialized) : node.tag ∈ writer := by
  have h : (node.tag, if node.perm.permission == .active then Access.write else .read) ∈
      tree.protectorEndAccesses call := by
    apply List.mem_filterMap.mpr
    exact ⟨node, mem, by simp [owner, init]⟩
  rw [shape.snapshot] at h
  cases writer <;> simp_all

private theorem target_shape {calls : List CallId} {source target : Tree} {call : CallId}
    {writer : Option Tag} (rel : TreeEqual calls .forwards source target)
    (shape : ActivatedExit source calls call writer) :
    ActivatedExit target calls call writer := by
  have localActive := target_local rel shape
  refine ⟨?_, localActive, target_cousins rel shape⟩
  rw [← shape.snapshot]
  symm
  apply snapshot_congr rel.metadata
  intro a ha b hb same
  refine ⟨init_eq (rel.permissions a ha b hb same).2, ?_⟩
  intro owner initialized
  have writerMem := snapshot_entry shape ha owner initialized
  have aActive := shape.localActive a.tag writerMem a ha (by simp)
  have bActive := localActive a.tag writerMem b hb (by simp [same])
  simp [aActive, bActive]

private def isCousin (writer : Option Tag) (tag : Tag) : Bool :=
  writer.any (fun via => accessRelation tag via == .cousin)

/-- Successful write at a cousin. The initialization status is retained. -/
private def cousinAfterWrite (calls : List CallId) (protector : Option Protector)
    (perm : LazyPermission) : LazyPermission :=
  { perm with permission :=
    if perm.permission = .reservedIM ∧ protectorActive calls protector = false then
      .reservedIM else .disabled }

private def update (calls : List CallId) (writer : Option Tag) (node : Node) : Node :=
  if isCousin writer node.tag then { node with perm := cousinAfterWrite calls node.protector node.perm } else node

private theorem update_metadata (calls : List CallId) (writer : Option Tag) (node : Node) :
    (update calls writer node).tag = node.tag ∧
      (update calls writer node).protector = node.protector := by
  unfold update
  split <;> exact ⟨rfl, rfl⟩

private theorem cousin_update {writer : Option Tag} {tag : Tag} :
    isCousin writer tag = true ↔ ∃ via ∈ writer, accessRelation tag via = .cousin := by
  cases writer <;> simp [isCousin]

private theorem prefix_unchanged {writer : Option Tag} {a b : Tag}
    (ab : a <+: b) (unchanged : isCousin writer b = false) : isCousin writer a = false := by
  cases writer with
  | none => rfl
  | some via =>
    apply Bool.eq_false_iff.mpr
    intro changed
    have ca : accessRelation a via = .cousin := by simpa [isCousin] using changed
    have cb : accessRelation b via ≠ .cousin := by simpa [isCousin] using unchanged
    have comparable : b <+: via ∨ via <+: b := by
      by_cases bv : b <+: via
      · exact Or.inl bv
      · exact Or.inr (Classical.byContradiction fun vb => cb (cousin_iff.mpr ⟨bv, vb⟩))
    rcases comparable with bv | vb
    · exact (cousin_iff.mp ca).1 (ab.trans bv)
    · rcases prefixes_comparable ab vb with av | va
      · exact (cousin_iff.mp ca).1 av
      · exact (cousin_iff.mp ca).2 va

-- An initialized live witness cannot be a cousin of the writer. If it belongs
-- to the ending call, it is the writer itself and cannot witness an unchanged node.
private theorem stable_witness {tree : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (shape : ActivatedExit tree calls call writer)
    {node : Node} (mem : node ∈ tree) (active : protectorActive calls node.protector = true)
    (initialized : node.perm.init = .initialized) {tag : Tag}
    (cousin : accessRelation node.tag tag = .cousin) (unchanged : isCousin writer tag = false) :
    node ∈ tree.map (update calls writer) ∧
      protectorActive (calls.filter (· != call)) node.protector = true := by
  have keep : isCousin writer node.tag = false := by
    apply Bool.eq_false_iff.mpr
    intro changed
    obtain ⟨via, hv, rel⟩ := cousin_update.mp changed
    have inactive := shape.noProtectedCousin via hv node mem rel initialized
    simp [active] at inactive
  have owner : node.protector.map Protector.call ≠ some call := by
    intro owner
    have viaMem := snapshot_entry shape mem owner initialized
    have rev : accessRelation tag node.tag = .cousin := by
      obtain ⟨a,b⟩ := cousin_iff.mp cousin
      exact cousin_iff.mpr ⟨b,a⟩
    have := cousin_update.mpr ⟨node.tag, viaMem, rev⟩
    simp [unchanged] at this
  exact ⟨List.mem_map.mpr ⟨node, mem, by simp [update, keep]⟩,
    active_filter.mpr ⟨active, owner⟩⟩

private theorem pseudo_conflicted_after {tree : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (shape : ActivatedExit tree calls call writer)
    {tag : Tag} (keep : isCousin writer tag = false) {p : Bool}
    (h : PseudoConflicted calls tree tag p) :
    PseudoConflicted (calls.filter (· != call)) (tree.map (update calls writer)) tag p := by
  cases h with
  | conflicted => exact .conflicted
  | cousin witness mem cousin active enabled init =>
    obtain ⟨mem', active'⟩ := stable_witness shape mem active init cousin keep
    exact .cousin witness mem' cousin active' enabled init

private theorem pseudo_disabled_after {tree : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (shape : ActivatedExit tree calls call writer)
    {tag : Tag} (keep : isCousin writer tag = false) {p : Permission}
    (h : PseudoDisabled calls tree tag p) :
    PseudoDisabled (calls.filter (· != call)) (tree.map (update calls writer)) tag p := by
  cases h with
  | disabled => exact .disabled
  | cousin witness p mem cousin active perm notIM =>
    obtain ⟨mem', active'⟩ := stable_witness shape mem active (by simp [perm]) cousin keep
    exact .cousin witness p mem' cousin active' perm notIM

-- An ending write turns a pseudo-disabled cousin into a literal Disabled witness.
private theorem disabled_parent_after {tree : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (shape : ActivatedExit tree calls call writer) {tag witness : Tag}
    (h : DisabledInPractice calls tree tag witness) :
    DisabledInPractice (calls.filter (· != call)) (tree.map (update calls writer)) tag witness := by
  obtain ⟨node, mem, same, pref, status⟩ := h
  obtain ⟨tagEq, _⟩ := update_metadata calls writer node
  refine ⟨update calls writer node, List.mem_map_of_mem mem, tagEq.trans same, pref, ?_⟩
  by_cases changed : isCousin writer node.tag = true
  · apply isDisabled_of_permission
    simp [update, changed, cousinAfterWrite, disabled_not_im status]
  · have keep := Bool.eq_false_iff.mpr changed
    rw [show update calls writer node = node by simp [update, keep]]
    generalize node.perm = perm at status ⊢
    cases status with
    | initialized => exact .initialized
    | lazy h => exact .lazy (pseudo_disabled_after shape (same ▸ keep) h)

private theorem frozen_parent_after {tree : Tree} {calls : List CallId} {writer : Option Tag}
    {tag witness : Tag} (keep : isCousin writer tag = false)
    (h : FrozenInPractice tree tag witness) :
    FrozenInPractice (tree.map (update calls writer)) tag witness := by
  obtain ⟨node, mem, same, pref, frozen⟩ := h
  have unchanged := prefix_unchanged (same ▸ pref) keep
  exact ⟨node, List.mem_map.mpr ⟨node, mem, by simp [update, unchanged]⟩, same, pref, frozen⟩

private theorem inactive_filter {calls : List CallId} {call : CallId} {p : Option Protector}
    (inactive : protectorActive calls p = false) :
    protectorActive (calls.filter (· != call)) p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have := (active_filter.mp h).1
  simp [inactive] at this

private theorem update_related {source target : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (sl : ActivatedExit source calls call writer)
    (sr : ActivatedExit target calls call writer)
    {tag : Tag} {prot : Option Protector} {l r : LazyPermission}
    (rel : PermEqUpTo calls source target tag prot .forwards l r) :
    PermEqUpTo (calls.filter (· != call)) (source.map (update calls writer))
      (target.map (update calls writer)) tag prot .forwards
      (if isCousin writer tag then cousinAfterWrite calls prot l else l)
      (if isCousin writer tag then cousinAfterWrite calls prot r else r) := by
  by_cases changed : isCousin writer tag = true
  · simp only [changed, ↓reduceIte]
    have equal (im : l.permission = .reservedIM ↔ r.permission = .reservedIM) :
        PermEqUpTo (calls.filter (· != call)) (source.map (update calls writer))
          (target.map (update calls writer)) tag prot .forwards
          (cousinAfterWrite calls prot l) (cousinAfterWrite calls prot r) := by
      have samePerm : cousinAfterWrite calls prot l = cousinAfterWrite calls prot r := by
        simp only [cousinAfterWrite, init_eq rel, im]
      rw [samePerm]
      exact .refl _
    cases rel with
    | disabledParent w hl hr init =>
      exact .disabledParent w (disabled_parent_after sl hl) (disabled_parent_after sr hr) init
    | pseudoDisabled hl hr =>
      exact equal (iff_of_false (disabled_not_im (.lazy hl)) (disabled_not_im (.lazy hr)))
    | directional _ dir => cases dir <;> exact equal (by simp)
    | refl | pseudo | postProtector | frozenParent => exact equal (by simp)
  · have keep := Bool.eq_false_iff.mpr changed
    simp only [keep, Bool.false_eq_true, ↓reduceIte]
    cases rel with
    | refl => exact .refl _
    | pseudo init _ hl hr =>
      cases active : protectorActive (calls.filter (· != call)) prot with
      | false => exact .postProtector init _ _ active
      | true =>
        exact .pseudo init active (pseudo_conflicted_after sl keep hl)
          (pseudo_conflicted_after sr keep hr)
    | postProtector init p q inactive =>
      exact .postProtector init p q (inactive_filter inactive)
    | pseudoDisabled hl hr =>
      exact .pseudoDisabled (pseudo_disabled_after sl keep hl) (pseudo_disabled_after sr keep hr)
    | disabledParent w hl hr init =>
      exact .disabledParent w (disabled_parent_after sl hl) (disabled_parent_after sr hr) init
    | frozenParent w init p q h =>
      exact .frozenParent w init p q (frozen_parent_after keep h)
    | directional init dir =>
      cases dir with
      | active inactive => exact .directional init (.active (inactive_filter inactive))
      | conflicted _ =>
        cases active : protectorActive (calls.filter (· != call)) prot with
        | false => exact .postProtector init true false active
        | true => exact .directional init (.conflicted active)

private theorem relation_after {source target : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (rel : TreeEqual calls .forwards source target)
    (sl : ActivatedExit source calls call writer) (sr : ActivatedExit target calls call writer) :
    TreeEqual (calls.filter (· != call)) .forwards
      (source.map (update calls writer)) (target.map (update calls writer)) := by
  refine ⟨?_, ?_⟩
  · simpa [List.map_map, Function.comp_def, (update_metadata _ _ _).1,
      (update_metadata _ _ _).2] using rel.metadata
  · intro newA ha newB hb same
    obtain ⟨a, haOld, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hbOld, rfl⟩ := List.mem_map.mp hb
    simp only [(update_metadata _ _ _).1, (update_metadata _ _ _).2] at same ⊢
    obtain ⟨prot, perms⟩ := rel.permissions a haOld b hbOld same
    refine ⟨prot, ?_⟩
    simpa only [update, ← same, ← prot, apply_ite (fun node : Node => node.perm)] using
      update_related sl sr perms

private theorem run_write {tree : Tree} {calls : List CallId} {call : CallId} {via : Tag}
    (shape : ActivatedExit tree calls call (some via)) :
    tree.accessNonChildren calls via .write = some (tree.map (update calls (some via))) := by
  unfold Tree.accessNonChildren
  have pointwise : ∀ node ∈ tree,
      (if (accessRelation node.tag via).isFromAncestor then some node
        else node.applyAccess calls via .write) = some (update calls (some via) node) := by
    intro node mem
    by_cases localNode : node.tag <+: via
    · have localRel := (accessRelation_isLocal_iff node.tag via).mpr localNode
      have noChild : (accessRelation node.tag via).isFromAncestor = false := by
        cases h : accessRelation node.tag via <;> simp_all [Relation.isLocal, Relation.isFromAncestor]
      have noCousin : accessRelation node.tag via ≠ .cousin := fun h => (cousin_iff.mp h).1 localNode
      have act := shape.localActive via (by simp) node mem localNode
      simp [noChild, update, isCousin, noCousin, Node.applyAccess, applyAccessPerm,
        applyAccessPermInner, afterAccessInit, act, localRel]
      cases node
      simp_all
    · by_cases descendant : via <+: node.tag
      · have diff : node.tag ≠ via := by
          intro same
          exact localNode (by simp [same])
        have child := (accessRelation_isFromAncestor_iff _ _).mpr ⟨descendant, diff⟩
        have noCousin : accessRelation node.tag via ≠ .cousin :=
          fun h => (cousin_iff.mp h).2 descendant
        simp [child, update, isCousin, noCousin]
      · have cousin := cousin_iff.mpr ⟨localNode, descendant⟩
        have safe := shape.noProtectedCousin via (by simp) node mem cousin
        obtain ⟨tag, prot, ini, perm⟩ := node
        cases ini <;> cases perm <;> cases h : protectorActive calls prot <;>
          simp_all [update, isCousin, cousinAfterWrite, Node.applyAccess, Relation.isFromAncestor,
            applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  clear shape
  induction tree with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, pointwise a (by simp), List.map_cons]
    simp [ih (fun node hn => pointwise node (List.mem_cons_of_mem _ hn))]

private theorem run_exit {tree : Tree} {calls : List CallId} {call : CallId} {writer : Option Tag}
    (active : call ∈ calls) (shape : ActivatedExit tree calls call writer) :
    tree.endCall calls call = some (tree.map (update calls writer), calls.filter (· != call)) := by
  simp only [Tree.endCall, List.contains_iff_mem.mpr active, Bool.not_true,
    shape.snapshot]
  cases writer with
  | none =>
    have eq : update calls none = id := rfl
    simp [eq]
  | some via =>
    simp [run_write shape]

theorem tree_endCall_match {calls : List CallId} {call : CallId}
    {source target : Tree} {writer : Option Tag} (active : call ∈ calls)
    (rel : TreeEqual calls .forwards source target)
    (shape : ActivatedExit source calls call writer) :
    ∃ source' target',
      source.endCall calls call = some (source', calls.filter (· != call)) ∧
      target.endCall calls call = some (target', calls.filter (· != call)) ∧
      TreeEqual (calls.filter (· != call)) .forwards source' target' := by
  have targetShape := target_shape rel shape
  exact ⟨_, _, run_exit active shape, run_exit active targetShape, relation_after rel shape targetShape⟩

private theorem collect_exists {κ α : Type} {keys : List κ} {f : κ → Option α}
    (defined : ∀ k ∈ keys, ∃ x, f k = some x) :
    ∃ patches, keys.mapM (fun k => (f k).map (k, ·)) = some patches := by
  induction keys with
  | nil => exact ⟨[], rfl⟩
  | cons k ks ih =>
    obtain ⟨x, step⟩ := defined k (by simp)
    obtain ⟨xs, steps⟩ := ih (fun j hj => defined j (List.mem_cons_of_mem _ hj))
    exact ⟨(k, x) :: xs, by simp [List.mapM_cons, step, steps]⟩

private theorem collect_lookup {κ α : Type} [DecidableEq κ] [BEq κ] [LawfulBEq κ]
    {keys : List κ} {f : κ → Option α} {patches : List (κ × α)}
    (run : keys.mapM (fun k => (f k).map (k, ·)) = some patches) (key : κ) :
    patches.lookup key = if key ∈ keys then f key else none := by
  induction keys generalizing patches with
  | nil =>
    have : patches = [] := by simpa using run.symm
    simp [this]
  | cons k ks ih =>
    cases hk : f k with
    | none => simp [List.mapM_cons, hk] at run
    | some x =>
      cases rest : ks.mapM (fun j => (f j).map (j, ·)) with
      | none => simp [List.mapM_cons, hk, rest] at run
      | some xs =>
        have eq : (k, x) :: xs = patches := by simpa [List.mapM_cons, hk, rest] using run
        subst patches
        by_cases same : key = k
        · subst key
          simp [hk]
        · simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same, same] using ih rest

private theorem collect_defined {κ α : Type} {keys : List κ} {f : κ → Option α}
    {patches : List (κ × α)} (run : keys.mapM (fun k => (f k).map (k, ·)) = some patches)
    {key : κ} (listed : key ∈ keys) : ∃ x, f key = some x := by
  induction keys generalizing patches with
  | nil => simp at listed
  | cons head rest ih =>
    cases h : f head with
    | none => simp [List.mapM_cons, h] at run
    | some headValue =>
      rcases List.mem_cons.mp listed with rfl | tail
      · exact ⟨headValue, h⟩
      · cases hr : rest.mapM (fun k => (f k).map (k, ·)) with
        | none => simp [List.mapM_cons, h, hr] at run
        | some values => exact ih hr tail

private theorem endByte_activated {tree : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} (active : call ∈ calls) (shape : ActivatedExit tree calls call writer) :
    endByte tree calls call =
      some (writer.map (fun _ => tree.map (update calls writer))) := by
  unfold endByte
  rw [shape.snapshot]
  cases writer <;> simp [run_exit active shape]

private theorem endTree_activated {tree : Sparse.Tree} {calls : List CallId} {call : CallId}
    {offsets : List Int} {writer : Int → Option Tag} (active : call ∈ calls)
    (shape : ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) calls call (writer off))
    (cover : ∀ off, writer off ≠ none → off ∈ offsets) :
    ∃ next, endTree tree calls call offsets = some next ∧
      ∀ off, next.map (Sparse.Item.project off) =
        (tree.map (Sparse.Item.project off)).map (update calls (writer off)) := by
  obtain ⟨patches, gather⟩ := collect_exists
    (keys := offsets) (f := fun off => endByte (tree.map (Sparse.Item.project off)) calls call)
    (fun off _ => ⟨_, endByte_activated active (shape off)⟩)
  refine ⟨tree.mapIdx (fun index item => { item with entries := fun off =>
    match (patches.lookup off).join with
    | none => item.entries off
    | some next => next[index]?.map Node.perm }), by simp [endTree, gather] <;> rfl, ?_⟩
  intro off
  have patch : (patches.lookup off).join =
      (writer off).map (fun _ =>
        (tree.map (Sparse.Item.project off)).map (update calls (writer off))) := by
    rw [collect_lookup gather]
    by_cases included : off ∈ offsets
    · simp [included, endByte_activated active (shape off)]
    · have none : writer off = none := Classical.byContradiction fun h => included (cover off h)
      simp [included, none]
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases found : tree[index]? with
  | none => rfl
  | some old =>
    simp only [Option.map_some]
    cases next : writer off with
    | none => simp [patch, next, Sparse.Item.project, Sparse.Item.effective, update, isCousin]
    | some via =>
      have byteAt :
          ((tree.map (Sparse.Item.project off)).map (update calls (some via)))[index]? =
            some (update calls (some via) (old.project off)) := by
        simp [found]
      have patchAt :
          (patches.lookup off).join =
            some ((tree.map (Sparse.Item.project off)).map (update calls (some via))) := by
        simpa only [next, Option.map_some] using patch
      simp only [Sparse.Item.project, Sparse.Item.effective, patchAt, byteAt, Option.map_some,
        Option.getD_some, Option.some.injEq]
      obtain ⟨tag, prot⟩ := update_metadata calls (some via) (old.project off)
      change (⟨old.info.path, old.info.protector,
        (update calls (some via) (old.project off)).perm⟩ : Node) =
        update calls (some via) (old.project off)
      generalize update calls (some via) (old.project off) = new at tag prot ⊢
      cases new
      simp_all [Sparse.Item.project]

private theorem block_cover {tree : Sparse.Tree} {calls : List CallId} {call : CallId}
    {writer : Int → Option Tag} {offsets : List Int}
    (shape : ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) calls call (writer off))
    (cover : ∀ off, Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] →
      off ∈ offsets) :
    ∀ off, writer off ≠ none → off ∈ offsets := by
  intro off scheduled
  apply cover off
  have snapshot := (shape off).snapshot
  rw [snapshot]
  cases h : writer off <;> simp_all

theorem endTree_projects {tree next : Sparse.Tree} {calls : List CallId} {call : CallId}
    {offsets : List Int} {writer : Int → Option Tag} (active : call ∈ calls)
    (shape : ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) calls call (writer off))
    (cover : ∀ off, Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] →
      off ∈ offsets)
    (step : endTree tree calls call offsets = some next) (off : Int) :
    Tree.endCall (tree.map (Sparse.Item.project off)) calls call =
      some (next.map (Sparse.Item.project off), calls.filter (· != call)) := by
  obtain ⟨final, run, project⟩ := endTree_activated active shape (block_cover shape cover)
  have same := Option.some.inj (step.symm.trans run)
  rw [same, project]
  exact run_exit active (shape off)

theorem endTree_frame {tree next : Sparse.Tree} {calls : List CallId} {call : CallId}
    {offsets : List Int} {off : Int}
    (step : endTree tree calls call offsets = some next)
    (skip : off ∉ offsets ∨ Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call = []) :
    next.map (fun item => (item.info, item.entries off)) =
      tree.map (fun item => (item.info, item.entries off)) := by
  unfold endTree at step
  cases gather : offsets.mapM
      (fun k => (endByte (tree.map (Sparse.Item.project k)) calls call).map (k, ·)) with
  | none => simp [gather] at step
  | some patches =>
    simp [gather] at step
    subst next
    have noPatch : (patches.lookup off).join = none := by
      rw [collect_lookup gather]
      by_cases listed : off ∈ offsets
      · have empty : Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call = [] :=
          skip.resolve_left (fun h => h listed)
        simp [listed, endByte, empty]
      · simp [listed]
    apply List.ext_getElem?
    intro index
    simp only [List.getElem?_map, List.getElem?_mapIdx]
    cases h : tree[index]? with
    | none => rfl
    | some item => simp [noPatch]

private theorem endBlock_activated {source target : Sparse.Blocks} {calls : List CallId}
    {call : CallId} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (active : call ∈ calls) (rel : BlocksEqual calls source target)
    (cover : plan.Covers source call)
    (shape : ∀ b tree, source b = some tree →
      ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) calls call (writer b off)) :
    ∀ b, ∃ left right,
      endBlock (source b) calls call (plan.offsets b) = some left ∧
      endBlock (target b) calls call (plan.offsets b) = some right ∧
      BlockEqual (calls.filter (· != call)) left right := by
  intro b
  have related := rel b
  cases hs : source b <;> cases ht : target b
  · exact ⟨none, none, rfl, rfl, trivial⟩
  · simp [hs, ht, BlockEqual] at related
  · simp [hs, ht, BlockEqual] at related
  · rename_i sourceTree targetTree
    simp only [hs, ht, BlockEqual] at related ⊢
    have left := shape b sourceTree hs
    have right := fun off => target_shape (related off) (left off)
    have covered := block_cover left (fun off scheduled =>
      (cover b sourceTree hs off scheduled).2)
    obtain ⟨sl, hsl, pl⟩ := endTree_activated active left covered
    obtain ⟨sr, hsr, pr⟩ := endTree_activated active right covered
    refine ⟨some sl, some sr, by simp [endBlock, hsl], by simp [endBlock, hsr], ?_⟩
    intro off
    rw [pl, pr]
    exact relation_after (related off) (left off) (right off)

theorem endCall_match {source target : Sparse.State} {call : CallId} {plan : EndPlan}
    {writer : Block → Int → Option Tag}
    (active : call ∈ source.calls) (calls : source.calls = target.calls)
    (related : BlocksEqual source.calls source.blocks target.blocks)
    (cover : plan.Covers source.blocks call)
    (shape : ∀ b tree, source.blocks b = some tree →
      ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) source.calls call (writer b off)) :
    ∃ sl sr,
      endCall source call plan =
        some { source with blocks := sl, calls := source.calls.filter (· != call) } ∧
      endCall target call plan =
        some { target with blocks := sr, calls := source.calls.filter (· != call) } ∧
      BlocksEqual (source.calls.filter (· != call)) sl sr ∧
      (∀ b, b ∉ plan.blocks → sl b = source.blocks b ∧ sr b = target.blocks b) := by
  have blocks := endBlock_activated active related cover shape
  obtain ⟨left, runLeft⟩ := collect_exists (keys := plan.blocks) (fun b _ =>
    let ⟨l, _, hl, _⟩ := blocks b
    ⟨l, hl⟩)
  obtain ⟨right, runRight⟩ := collect_exists (keys := plan.blocks) (fun b _ =>
    let ⟨_, r, _, hr, _⟩ := blocks b
    ⟨r, hr⟩)
  have leftAt := collect_lookup runLeft
  have rightAt := collect_lookup runRight
  have stays : ∀ b, b ∉ plan.blocks →
      (left.lookup b).getD (source.blocks b) = source.blocks b ∧
      (right.lookup b).getD (target.blocks b) = target.blocks b := by
    intro b outside
    simp [leftAt b, rightAt b, outside]
  refine ⟨_, _, ?_, ?_, ?_, stays⟩
  · simp [endCall, accessAll, active, runLeft]
  · simp [endCall, accessAll, ← calls, active, runRight]
  intro b
  dsimp only
  by_cases included : b ∈ plan.blocks
  · obtain ⟨l, r, hl, hr, eq⟩ := blocks b
    simpa [leftAt b, rightAt b, included, hl, hr] using eq
  · obtain ⟨hl, hr⟩ := stays b included
    rw [hl, hr]
    have old := related b
    cases hs : source.blocks b <;> cases ht : target.blocks b <;> simp [hs, ht, BlockEqual] at old ⊢
    rename_i sourceTree targetTree
    intro off
    have leftShape := shape b sourceTree hs off
    have writerNone : writer b off = none := by
      cases h : writer b off with
      | none => rfl
      | some via =>
        have scheduled := leftShape.snapshot
        rw [h] at scheduled
        exact (included (cover b sourceTree hs off (by simp [scheduled])).1).elim
    have step := relation_after (old off) leftShape (target_shape (old off) leftShape)
    have updateNone : update source.calls none = id := rfl
    simpa [writerNone, updateNone] using step

theorem target_covers {source target : Sparse.Blocks} {calls : List CallId}
    {call : CallId} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (related : BlocksEqual calls source target) (cover : plan.Covers source call)
    (shape : ∀ b tree, source b = some tree →
      ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) calls call (writer b off)) :
    plan.Covers target call := by
  intro b right hr off scheduled
  have rel := related b
  cases hl : source b with
  | none => simp [BlockEqual, hl, hr] at rel
  | some left =>
    simp only [BlockEqual, hl, hr] at rel
    have leftShape := shape b left hl off
    have rightShape := target_shape (rel off) leftShape
    apply cover b left hl off
    rwa [leftShape.snapshot, ← rightShape.snapshot]

private theorem endTree_eq_of_cover {tree left right : Sparse.Tree} {calls : List CallId}
    {call : CallId} {xs ys : List Int}
    (hx : endTree tree calls call xs = some left) (hy : endTree tree calls call ys = some right)
    (cover : ∀ off, Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] →
      (off ∈ xs ↔ off ∈ ys)) :
    left = right := by
  unfold endTree at hx hy
  cases gx : xs.mapM (fun off =>
    (endByte (tree.map (Sparse.Item.project off)) calls call).map (off, ·)) with
  | none => simp [gx] at hx
  | some px =>
    cases gy : ys.mapM (fun off =>
      (endByte (tree.map (Sparse.Item.project off)) calls call).map (off, ·)) with
    | none => simp [gy] at hy
    | some py =>
      simp [gx] at hx
      simp [gy] at hy
      subst left right
      have patches : ∀ off, (px.lookup off).join = (py.lookup off).join := by
        intro off
        rw [collect_lookup gx, collect_lookup gy]
        by_cases empty : Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call = []
        · by_cases mx : off ∈ xs <;> by_cases my : off ∈ ys <;> simp [mx, my, endByte, empty]
        · by_cases mx : off ∈ xs
          · simp [mx, (cover off empty).mp mx]
          · have my : off ∉ ys := fun mem => mx ((cover off empty).mpr mem)
            simp [mx, my]
      simp only [patches]

private theorem endTree_nil (tree : Sparse.Tree) (calls : List CallId) (call : CallId) :
    endTree tree calls call [] = some tree := by
  change some (tree.mapIdx (fun _ item => item)) = some tree
  congr 1
  apply List.ext_getElem?
  intro i
  cases h : tree[i]? <;> simp [List.getElem?_mapIdx, h]

theorem accessAll_eq_of_covers {blocks left right : Sparse.Blocks} {calls : List CallId}
    {call : CallId} {p q : EndPlan} (hp : p.Covers blocks call) (hq : q.Covers blocks call)
    (hl : accessAll blocks calls call p = some left)
    (hr : accessAll blocks calls call q = some right) :
    left = right := by
  unfold accessAll at hl hr
  cases gp : p.blocks.mapM (fun b => (endBlock (blocks b) calls call (p.offsets b)).map (b, ·)) with
  | none => simp [gp] at hl
  | some lp =>
    cases gq : q.blocks.mapM (fun b => (endBlock (blocks b) calls call (q.offsets b)).map (b, ·)) with
    | none => simp [gq] at hr
    | some rp =>
      simp [gp] at hl
      simp [gq] at hr
      subst left right
      funext b
      change (lp.lookup b).getD (blocks b) = (rp.lookup b).getD (blocks b)
      have atBlock : ∀ (plan : EndPlan) (patches : List (Block × Option Sparse.Tree)),
          (plan.blocks.mapM (fun b =>
            (endBlock (blocks b) calls call (plan.offsets b)).map (b, ·)) = some patches) →
          (b ∈ plan.blocks → ∃ v, endBlock (blocks b) calls call (plan.offsets b) = some v) ∧
          patches.lookup b = if b ∈ plan.blocks then endBlock (blocks b) calls call (plan.offsets b)
            else none := by
        intro plan patches gather
        have lookup := collect_lookup gather b
        refine ⟨?_, lookup⟩
        intro listed
        exact collect_defined gather listed
      obtain ⟨dp, lpAt⟩ := atBlock p lp gp
      obtain ⟨dq, rpAt⟩ := atBlock q rp gq
      rw [lpAt, rpAt]
      cases hb : blocks b with
      | none => by_cases mp : b ∈ p.blocks <;> by_cases mq : b ∈ q.blocks <;> simp [mp, mq, endBlock]
      | some tree =>
        have result : ∀ plan : EndPlan, plan.Covers blocks call →
            (b ∈ plan.blocks → ∃ v, endBlock (some tree) calls call (plan.offsets b) = some v) →
            ∃ next, (if b ∈ plan.blocks then endBlock (some tree) calls call (plan.offsets b)
                else none).getD (some tree) = some next ∧
              endTree tree calls call (if b ∈ plan.blocks then plan.offsets b else []) = some next ∧
              ∀ off, Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] →
                off ∈ (if b ∈ plan.blocks then plan.offsets b else []) := by
          intro plan cover defined
          have covered : ∀ off,
              Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] →
              off ∈ (if b ∈ plan.blocks then plan.offsets b else []) := by
            intro off scheduled
            obtain ⟨listed, offset⟩ := cover b tree hb off scheduled
            simpa [listed] using offset
          by_cases listed : b ∈ plan.blocks
          · obtain ⟨res, run⟩ := defined listed
            cases ht : endTree tree calls call (plan.offsets b) with
            | none => simp [endBlock, ht] at run
            | some next => exact ⟨next, by simp [listed, endBlock, ht], by simp [listed, ht], covered⟩
          · exact ⟨tree, by simp [listed], by simp [listed, endTree_nil], covered⟩
        obtain ⟨tl, lpAt, runl, cp⟩ := result p hp (by simpa only [hb] using dp)
        obtain ⟨tr, rpAt, runr, cq⟩ := result q hq (by simpa only [hb] using dq)
        simpa only [lpAt, rpAt, Option.some.injEq] using
          endTree_eq_of_cover runl runr (fun off h => iff_of_true (cp off h) (cq off h))

/-- A successful activated exit preserves disabled ancestors at the
projected byte, including when their witnessing cousin's call ends. -/
theorem disabled_after_endCall {tree next : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} {tag witness : Tag} (active : call ∈ calls)
    (shape : ProtectorEnd.ActivatedExit tree calls call writer)
    (step : tree.endCall calls call = some (next, calls.filter (· != call)))
    (disabled : ProtectedWrite.DisabledInPractice calls tree tag witness) :
    ProtectedWrite.DisabledInPractice (calls.filter (· != call)) next tag witness := by
  rw [run_exit active shape] at step
  cases step
  exact disabled_parent_after shape disabled

/-- An end-tree patch does not change the ordered numeric tags, paths,
protector descriptors, or lazy defaults. -/
theorem endTree_preserves_info {tree next : Sparse.Tree} {calls : List CallId} {call : CallId}
    {offsets : List Int} (step : ProtectorEnd.endTree tree calls call offsets = some next) :
    next.map Sparse.Item.info = tree.map Sparse.Item.info := by
  unfold ProtectorEnd.endTree at step
  cases gather : offsets.mapM
      (fun off => (ProtectorEnd.endByte (tree.map (Sparse.Item.project off)) calls call).map (off, ·)) with
  | none => simp [gather] at step
  | some patches =>
    simp [gather] at step
    subst next
    apply List.ext_getElem?
    intro i
    cases found : tree[i]? <;> simp [List.getElem?_mapIdx, found]

/-- A covering physical block fold is a successful end-block patch at
each block. Omitted blocks have empty snapshots at all offsets. -/
theorem accessAll_at {blocks next : Sparse.Blocks} {calls : List CallId} {call : CallId}
    {plan : ProtectorEnd.EndPlan} (cover : plan.Covers blocks call)
    (step : ProtectorEnd.accessAll blocks calls call plan = some next) (b : Block) :
    let offsets := if b ∈ plan.blocks then plan.offsets b else []
    ProtectorEnd.endBlock (blocks b) calls call offsets = some (next b) ∧
      ∀ tree, blocks b = some tree → ∀ off,
        Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] → off ∈ offsets := by
  unfold ProtectorEnd.accessAll at step
  cases gather : plan.blocks.mapM
      (fun k => (ProtectorEnd.endBlock (blocks k) calls call (plan.offsets k)).map (k, ·)) with
  | none => simp [gather] at step
  | some patches =>
    simp [gather] at step
    subst next
    dsimp only
    rw [collect_lookup gather]
    by_cases listed : b ∈ plan.blocks
    · obtain ⟨patch, ran⟩ := collect_defined gather listed
      simp only [listed, ite_true, ran, Option.getD_some, true_and]
      exact fun tree found off nonempty => (cover b tree found off nonempty).2
    · simp only [listed, ite_false, Option.getD_none]
      refine ⟨?_, fun tree found off nonempty => (listed (cover b tree found off nonempty).1).elim⟩
      cases present : blocks b
      · rfl
      · simp [ProtectorEnd.endBlock, endTree_nil]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd
