module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open ProtectedWrite

private theorem node_read {calls : List CallId} {via : Tag} {item next : Node}
    (step : item.applyAccess calls via .read = some next) :
    next.tag = item.tag ∧ next.protector = item.protector ∧
      applyAccessPerm .read (accessRelation item.tag via) (protectorActive calls item.protector)
        item.perm = some next.perm := by
  unfold Node.applyAccess at step
  cases run : applyAccessPerm .read (accessRelation item.tag via)
      (protectorActive calls item.protector) item.perm with
  | none => simp [run] at step
  | some perm =>
    simp only [run, Option.map_some, Option.some.injEq] at step
    subst next
    exact ⟨rfl, rfl, rfl⟩

private theorem aligned_read {calls : List CallId} {via : Tag} {tree next : Tree}
    (step : tree.mapM (fun node => node.applyAccess calls via .read) = some next) :
    List.Forall₂ (fun node post => node.applyAccess calls via .read = some post) tree next :=
  List.mapM_eq_some_iff_forall₂.mp step

theorem read_image {calls : List CallId} {via : Tag} {tree next : Tree}
    (step : tree.mapM (fun node => node.applyAccess calls via .read) = some next)
    {node : Node} (mem : node ∈ tree) :
    ∃ post ∈ next, post.tag = node.tag ∧ post.protector = node.protector ∧
      applyAccessPerm .read (accessRelation node.tag via) (protectorActive calls node.protector)
        node.perm = some post.perm := by
  have aligned := aligned_read step
  clear step
  induction aligned with
  | nil => simp at mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_, List.mem_cons_self, node_read head⟩
    · obtain ⟨post, hp, facts⟩ := ih tail
      exact ⟨post, List.mem_cons_of_mem _ hp, facts⟩

private theorem read_preimage {calls : List CallId} {via : Tag} {tree next : Tree}
    (step : tree.mapM (fun node => node.applyAccess calls via .read) = some next)
    {post : Node} (mem : post ∈ next) :
    ∃ node ∈ tree, post.tag = node.tag ∧ post.protector = node.protector ∧
      applyAccessPerm .read (accessRelation node.tag via) (protectorActive calls node.protector)
        node.perm = some post.perm := by
  have aligned := aligned_read step
  clear step
  induction aligned with
  | nil => simp at mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_, List.mem_cons_self, node_read head⟩
    · obtain ⟨node, hn, facts⟩ := ih tail
      exact ⟨node, List.mem_cons_of_mem _ hn, facts⟩

private theorem read_metadata {calls : List CallId} {via : Tag} {tree next : Tree}
    (step : tree.mapM (fun node => node.applyAccess calls via .read) = some next) :
    next.map (fun node => (node.tag, node.protector)) = tree.map (fun node => (node.tag, node.protector)) := by
  have aligned := aligned_read step
  clear step
  induction aligned with
  | nil => rfl
  | cons head _ ih =>
    have facts := node_read head
    simp [facts.1, facts.2.1, ih]

private theorem read_init {rel : Relation} {live : Bool} {old new : LazyPermission}
    (run : applyAccessPerm .read rel live old = some new) :
    new.init = afterAccessInit rel old.init := by
  have spec := (applyAccessPerm_eq_some_iff ..).mp run
  cases h : new.init <;> cases localRead : rel.isLocal <;> cases prior : old.init <;>
    simp_all [afterAccessInit]

private theorem read_disabled {rel : Relation} {live : Bool} {old new : LazyPermission}
    (run : applyAccessPerm .read rel live old = some new) (disabled : old.permission = .disabled) :
    rel.isLocal = false ∧ new = old := by
  cases old with
  | mk init perm =>
    cases disabled
    cases localRead : rel.isLocal <;> cases init <;> cases live <;>
      simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit, bind]

private theorem read_frozen {rel : Relation} {live : Bool} {new : LazyPermission}
    (run : applyAccessPerm .read rel live ⟨.initialized, .frozen⟩ = some new) :
    new = ⟨.initialized, .frozen⟩ := by
  cases localRead : rel.isLocal <;> cases live <;>
    simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] using run.symm

private theorem read_live_active {rel : Relation} {new : LazyPermission}
    (run : applyAccessPerm .read rel true ⟨.initialized, .active⟩ = some new) :
    rel.isLocal = true ∧ new = ⟨.initialized, .active⟩ := by
  cases localRead : rel.isLocal <;>
    simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit, bind]

private theorem read_reserved {rel : Relation} {live conflicted : Bool} {init : InitStatus}
    {new : LazyPermission} (run : applyAccessPerm .read rel live ⟨init, .reserved conflicted⟩ = some new) :
    new = ⟨afterAccessInit rel init, .reserved (conflicted || (!rel.isLocal && live))⟩ := by
  cases localRead : rel.isLocal <;> cases live <;> cases conflicted <;> cases init <;>
    simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] using run.symm

private theorem read_keeps_noninterior {rel : Relation} {live : Bool} {old new : LazyPermission}
    (run : applyAccessPerm .read rel live old = some new) (nonInterior : old.permission ≠ .reservedIM) :
    new.permission ≠ .reservedIM := by
  cases old with
  | mk init permission =>
    have inner := (applyAccessPerm_eq_some_iff ..).mp run |>.1
    intro impossible
    rw [impossible] at inner
    cases localRead : rel.isLocal <;> cases live <;> cases permission
    all_goals (try (rename_i conflicted; cases conflicted)) <;>
      simp [applyAccessPermInner, localRead] at inner nonInterior

private theorem cousin_foreign {witness tag via : Tag}
    (cousin : accessRelation witness tag = .cousin)
    (localWitness : (accessRelation witness via).isLocal = true) :
    (accessRelation tag via).isLocal = false := by
  cases read : (accessRelation tag via).isLocal
  · rfl
  · have left := (accessRelation_isLocal_iff ..).mp localWitness
    have right := (accessRelation_isLocal_iff ..).mp read
    rcases List.prefix_or_prefix_of_prefix left right with sub | sub
    · have localRead := (accessRelation_isLocal_iff ..).mpr sub
      rw [cousin] at localRead
      cases localRead
    · unfold accessRelation at cousin
      split at cousin
      · cases cousin
      · split at cousin
        · cases cousin
        · rw [List.isPrefixOf_iff_prefix.mpr sub] at cousin
          cases cousin

private theorem pseudo_conflict_after {calls : List CallId} {via tag : Tag} {tree next : Tree}
    {conflicted extra : Bool}
    (run : tree.mapM (fun node => node.applyAccess calls via .read) = some next)
    (old : PseudoConflicted calls tree tag conflicted) :
    PseudoConflicted calls next tag (conflicted || extra) := by
  cases old with
  | conflicted => exact .conflicted
  | cousin witness member cousin live nonDisabled init =>
    cases extra
    · obtain ⟨post, hp, same, protector, access⟩ := read_image run member
      have initialized : post.perm.init = .initialized := by simp [read_init access, afterAccessInit, init]
      have guard := (applyAccessPerm_eq_some_iff ..).mp access |>.2.2
      exact .cousin post hp (same ▸ cousin) (protector ▸ live) (guard live initialized) initialized
    · exact .conflicted

private theorem pseudo_disabled_after {calls : List CallId} {via tag : Tag} {tree next : Tree}
    {old new : LazyPermission} {protector : Option Protector}
    (run : tree.mapM (fun node => node.applyAccess calls via .read) = some next)
    (held : PseudoDisabled calls tree tag old.permission)
    (access : applyAccessPerm .read (accessRelation tag via) (protectorActive calls protector)
      old = some new) :
    (accessRelation tag via).isLocal = false ∧ PseudoDisabled calls next tag new.permission := by
  cases old with
  | mk init perm =>
    cases held with
    | disabled =>
      obtain ⟨foreign, rfl⟩ := read_disabled access rfl
      exact ⟨foreign, .disabled⟩
    | cousin witness perm member cousin live active nonInterior =>
      obtain ⟨post, hp, same, proto, update⟩ := read_image run member
      rw [live, active] at update
      obtain ⟨localWitness, stillActive⟩ := read_live_active update
      exact ⟨cousin_foreign cousin localWitness,
        .cousin post _ hp (same ▸ cousin) (proto ▸ live) stillActive
          (read_keeps_noninterior access nonInterior)⟩

private theorem disabled_parent_after {calls : List CallId} {via tag witness : Tag}
    {tree next : Tree} (run : tree.mapM (fun node => node.applyAccess calls via .read) = some next)
    (old : DisabledInPractice calls tree tag witness) :
    (accessRelation tag via).isLocal = false ∧ DisabledInPractice calls next tag witness := by
  obtain ⟨node, member, named, ancestor, disabled⟩ := old
  obtain ⟨post, hp, same, _, access⟩ := read_image run member
  have witnessAfter : (accessRelation witness via).isLocal = false ∧
      IsDisabled calls next witness post.perm := by
    rw [named] at access
    cases perm : node.perm with
    | mk init current =>
      rw [perm] at access disabled
      cases disabled with
      | initialized =>
        obtain ⟨foreign, new⟩ := read_disabled access rfl
        exact ⟨foreign, new ▸ .initialized⟩
      | lazy prior =>
        obtain ⟨foreign, nextDisabled⟩ := pseudo_disabled_after run prior access
        have initialized : post.perm.init = .lazy := by simp [read_init access, afterAccessInit, foreign]
        have permEq : post.perm = ⟨.lazy, post.perm.permission⟩ := by
          cases h : post.perm with
          | mk init permission =>
            have sameInit : init = .lazy := by simpa only [h] using initialized
            cases sameInit
            rfl
        rw [permEq]
        exact ⟨foreign, .lazy nextDisabled⟩
  refine ⟨?_, ⟨post, hp, same.trans named, ancestor, witnessAfter.2⟩⟩
  cases localRead : (accessRelation tag via).isLocal
  · rfl
  · have parentLocal := (accessRelation_isLocal_iff ..).mpr
      (ancestor.trans ((accessRelation_isLocal_iff ..).mp localRead))
    rw [witnessAfter.1] at parentLocal
    cases parentLocal

private theorem frozen_parent_after {calls : List CallId} {via tag witness : Tag}
    {tree next : Tree} (run : tree.mapM (fun node => node.applyAccess calls via .read) = some next)
    (old : FrozenInPractice tree tag witness) :
    FrozenInPractice next tag witness := by
  obtain ⟨node, member, named, ancestor, frozen⟩ := old
  obtain ⟨post, hp, same, _, access⟩ := read_image run member
  rw [frozen] at access
  exact ⟨post, hp, same.trans named, ancestor, read_frozen access⟩

private theorem one_sided_after {rel : Relation} {live : Bool} {init : InitStatus}
    {a b : Permission} {newA newB : LazyPermission} (old : OneSidedSim live a b)
    (left : applyAccessPerm .read rel live ⟨init, a⟩ = some newA)
    (right : applyAccessPerm .read rel live ⟨init, b⟩ = some newB) :
    newA = newB ∨ ∃ i, newA.init = i ∧ newB.init = i ∧
      OneSidedSim live newA.permission newB.permission := by
  cases old with
  | active dead =>
    subst live
    cases localRead : rel.isLocal
    · have l : newA = ⟨init, .frozen⟩ := by
        simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] using left.symm
      have r : newB = ⟨init, .frozen⟩ := by
        simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] using right.symm
      exact Or.inl (l.trans r.symm)
    · have l : newA = ⟨.initialized, .frozen⟩ := by
        simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] using left.symm
      have r : newB = ⟨.initialized, .active⟩ := by
        simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] using right.symm
      rw [l, r]
      exact Or.inr ⟨_, rfl, rfl, .active rfl⟩
  | conflicted active =>
    subst live
    rw [read_reserved left, read_reserved right]
    cases rel.isLocal
    · exact Or.inl (by simp)
    · simp only [Bool.not_true, Bool.false_and, Bool.or_false]
      exact Or.inr ⟨_, rfl, rfl, .conflicted rfl⟩

private theorem directional_after {direction : Direction} {rel : Relation} {live : Bool}
    {init : InitStatus} {a b : Permission} {newA newB : LazyPermission}
    (old : DirectionalSim direction live a b)
    (left : applyAccessPerm .read rel live ⟨init, a⟩ = some newA)
    (right : applyAccessPerm .read rel live ⟨init, b⟩ = some newB) :
    newA = newB ∨ ∃ i, newA.init = i ∧ newB.init = i ∧
      DirectionalSim direction live newA.permission newB.permission := by
  cases direction
  · exact one_sided_after old left right
  · rcases one_sided_after old right left with equal | ⟨i, hR, hL, step⟩
    · exact Or.inl equal.symm
    · exact Or.inr ⟨i, hL, hR, step⟩

theorem read_permission_relation {calls : List CallId} {via tag : Tag} {prot : Option Protector}
    {direction : Direction} {left right nextLeft nextRight : Tree} {a b newA newB : LazyPermission}
    (related : PermEqUpTo calls left right tag prot direction a b)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (stepR : right.mapM (fun node => node.applyAccess calls via .read) = some nextRight)
    (readL : applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) a = some newA)
    (readR : applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) b = some newB) :
    PermEqUpTo calls nextLeft nextRight tag prot direction newA newB := by
  cases related with
  | refl =>
    rw [Option.some.inj (readL.symm.trans readR)]
    exact .refl _
  | pseudo init live oldL oldR =>
    rw [read_reserved readL, read_reserved readR]
    exact .pseudo _ live (pseudo_conflict_after stepL oldL) (pseudo_conflict_after stepR oldR)
  | postProtector init p q dead =>
    simp only [read_reserved readL, read_reserved readR, dead, Bool.and_false, Bool.or_false]
    exact .postProtector _ p q dead
  | pseudoDisabled oldL oldR =>
    obtain ⟨foreign, keptL⟩ := pseudo_disabled_after stepL oldL readL
    obtain ⟨_, keptR⟩ := pseudo_disabled_after stepR oldR readR
    have initL : newA.init = .lazy := by simp [read_init readL, afterAccessInit, foreign]
    have initR : newB.init = .lazy := by simp [read_init readR, afterAccessInit, foreign]
    cases newA; cases newB
    cases initL; cases initR
    exact .pseudoDisabled keptL keptR
  | disabledParent witness oldL oldR sameInit =>
    obtain ⟨_, keptL⟩ := disabled_parent_after stepL oldL
    obtain ⟨_, keptR⟩ := disabled_parent_after stepR oldR
    exact .disabledParent witness keptL keptR (by simp [read_init readL, read_init readR, sameInit])
  | frozenParent witness init p q frozen =>
    rw [read_reserved readL, read_reserved readR]
    apply PermEqUpTo.frozenParent witness
    cases direction
    · exact frozen_parent_after stepL frozen
    · exact frozen_parent_after stepR frozen
  | directional init old =>
    rcases directional_after old readL readR with rfl | ⟨i, hL, hR, post⟩
    · exact .refl _
    · cases newA; cases newB
      cases hL; cases hR
      exact .directional _ post

theorem read_tree_relation {calls : List CallId} {via : Tag} {direction : Direction}
    {left right nextLeft nextRight : Tree}
    (related : TreeEqual calls direction left right)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (stepR : right.mapM (fun node => node.applyAccess calls via .read) = some nextRight) :
    TreeEqual calls direction nextLeft nextRight := by
  refine ⟨by rw [read_metadata stepL, read_metadata stepR, related.metadata], ?_⟩
  intro a ha b hb same
  obtain ⟨oldA, oldHA, tagA, protA, runA⟩ := read_preimage stepL ha
  obtain ⟨oldB, oldHB, tagB, protB, runB⟩ := read_preimage stepR hb
  have tags : oldA.tag = oldB.tag := tagA.symm.trans (same.trans tagB)
  obtain ⟨prot, oldRel⟩ := related.permissions _ oldHA _ oldHB tags
  refine ⟨protA.trans (prot.trans protB.symm), ?_⟩
  rw [tagA, protA]
  rw [← tags, ← prot] at runB
  exact read_permission_relation oldRel stepL stepR runA runB

private theorem read_reserved_exists {rel : Relation} {live bit : Bool} {init : InitStatus} :
    ∃ next, applyAccessPerm .read rel live ⟨init, .reserved bit⟩ = some next := by
  cases localRead : rel.isLocal <;> cases live <;> cases bit <;> cases init <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead]

private theorem read_unprotected_exists {rel : Relation} {old : LazyPermission}
    (canRead : rel.isLocal = false ∨ old.permission ≠ .disabled) :
    ∃ next, applyAccessPerm .read rel false old = some next := by
  cases old with
  | mk init perm =>
    cases localRead : rel.isLocal <;> cases perm
    all_goals (try (rename_i bit; cases bit)) <;>
      simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]

private theorem foreign_lazy_read_exists {rel : Relation} {live : Bool} {perm : Permission}
    (foreign : rel.isLocal = false) :
    ∃ next, applyAccessPerm .read rel live ⟨.lazy, perm⟩ = some next := by
  cases live <;> cases perm
  all_goals (try (rename_i bit; cases bit)) <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign]

/-- At a live protected descendant of a Disabled-in-practice witness,
initialization would force that ancestor to be initialized and non-Disabled. -/
private theorem live_below_disabled_is_lazy {calls : List CallId} {tree : Tree} {tag witness : Tag}
    {perm : LazyPermission} (held : DisabledInPractice calls tree tag witness)
    (parents : ∀ parent ∈ tree, parent.tag <+: tag → perm.init = .initialized →
      parent.perm.init = .initialized ∧ parent.perm.permission ≠ .disabled) :
    perm.init = .lazy := by
  cases init : perm.init
  · rfl
  · obtain ⟨parent, hp, named, prefixTag, condition⟩ := held
    obtain ⟨parentInit, parentAllowed⟩ := parents parent hp (named.symm ▸ prefixTag) init
    have impossible (entry : LazyPermission) (disabled : IsDisabled calls tree witness entry)
        (initialized : entry.init = .initialized) (allowed : entry.permission ≠ .disabled) : False := by
      cases disabled with
      | initialized => exact allowed rfl
      | lazy => cases initialized
    exact (impossible _ condition parentInit parentAllowed).elim

theorem read_permission_exists {calls : List CallId} {via tag : Tag} {prot : Option Protector}
    {direction : Direction} {left right nextLeft : Tree} {a b newA : LazyPermission}
    (related : PermEqUpTo calls left right tag prot direction a b)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (readL : applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) a = some newA)
    (parents : ∀ parent ∈ right, parent.tag <+: tag → b.init = .initialized →
      parent.perm.init = .initialized ∧
        (protectorActive calls prot = true → parent.perm.permission ≠ .disabled)) :
    ∃ newB, applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) b = some newB := by
  cases related with
  | refl => exact ⟨_, readL⟩
  | pseudo => exact read_reserved_exists
  | postProtector => exact read_reserved_exists
  | pseudoDisabled oldL _ =>
    exact foreign_lazy_read_exists (pseudo_disabled_after stepL oldL readL).1
  | disabledParent witness oldL oldR _ =>
    have foreign := (disabled_parent_after stepL oldL).1
    cases live : protectorActive calls prot
    · exact read_unprotected_exists (Or.inl foreign)
    · have lazyTarget := live_below_disabled_is_lazy oldR (fun parent mem prefixTag init => by
        obtain ⟨initialized, enabled⟩ := parents parent mem prefixTag init
        exact ⟨initialized, enabled live⟩)
      cases b with
      | mk init perm =>
        cases lazyTarget
        exact foreign_lazy_read_exists foreign
  | frozenParent => exact read_reserved_exists
  | directional init ordered =>
    cases direction
    · cases ordered with
      | active dead =>
        rw [dead]
        exact read_unprotected_exists (Or.inr (by intro no; cases no))
      | conflicted => exact read_reserved_exists
    · cases ordered with
      | active dead =>
        rw [dead]
        exact read_unprotected_exists (Or.inr (by intro no; cases no))
      | conflicted => exact read_reserved_exists

theorem mapM_exists_of_pointwise {α β : Type} {items : List α} {f : α → Option β}
    (each : ∀ item ∈ items, ∃ next, f item = some next) :
    ∃ next, items.mapM f = some next := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons head tail ih =>
    obtain ⟨value, step⟩ := each head List.mem_cons_self
    obtain ⟨rest, reads⟩ := ih (fun item mem => each item (List.mem_cons_of_mem _ mem))
    exact ⟨value :: rest, by simp [List.mapM_cons, step, reads]⟩

theorem read_tree_exists {calls : List CallId} {via : Tag} {direction : Direction}
    {left right nextLeft : Tree}
    (related : TreeEqual calls direction left right)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (parents : ∀ parent ∈ right, ∀ item ∈ right, parent.tag <+: item.tag → item.perm.init = .initialized →
      parent.perm.init = .initialized ∧
        (protectorActive calls item.protector = true → parent.perm.permission ≠ .disabled)) :
    ∃ nextRight, right.mapM (fun node => node.applyAccess calls via .read) = some nextRight := by
  have each : ∀ item ∈ right, ∃ next, item.applyAccess calls via .read = some next := by
    intro item mem
    let key (node : Node) := (node.tag, node.protector)
    have keyMem : key item ∈ left.map key := by
      rw [show left.map key = right.map key from related.metadata]
      exact List.mem_map_of_mem mem
    obtain ⟨old, hold, keyEq⟩ := List.mem_map.mp keyMem
    have tag := congrArg Prod.fst keyEq
    have prot := congrArg Prod.snd keyEq
    obtain ⟨_, _, _, _, readL⟩ := read_image stepL hold
    have pair := (related.permissions old hold item mem tag).2
    change old.tag = item.tag at tag
    change old.protector = item.protector at prot
    rw [tag, prot] at pair readL
    obtain ⟨new, readR⟩ := read_permission_exists pair stepL readL
      (fun parent hp before init => parents parent hp item mem before init)
    exact ⟨{ item with perm := new }, by simp [Node.applyAccess, readR]⟩
  exact mapM_exists_of_pointwise each

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
