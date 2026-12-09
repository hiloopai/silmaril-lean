module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
open OpenCall (Program ScalarRel FramedState seq)
open ProtectedWrite ProtectorEnd

theorem foreign_write {rel : Relation} (foreign : rel.isLocal = false)
    (active : Bool) (old : LazyPermission) :
    applyAccessPerm .write rel active old =
      if active && old.init == .initialized then none else
        some ⟨old.init, if !active && old.permission == .reservedIM then .reservedIM else .disabled⟩ := by
  obtain ⟨init, permission⟩ := old
  cases init <;> cases permission <;> cases active <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign]

theorem write_blocked {tree : Sparse.Tree} {calls : List CallId} {loc : Location}
    {via : Sparse.NumericTag} {writer cousin : Sparse.Item}
    (found : tree.find? (fun item => item.info.tag == via) = some writer)
    (member : cousin ∈ tree) (foreign : (accessRelation cousin.info.path writer.info.path).isLocal = false)
    (initialized : (cousin.effective loc.2).init = .initialized)
    (live : protectorActive calls cousin.info.protector = true) :
    ProtectedWrite.write tree calls ⟨loc, via, 1⟩ = none := by
  have fail : writeAt calls writer.info.path cousin loc.2 = none := by
    simp [writeAt, foreign_write foreign, initialized, live]
  have bad : writeItem calls writer.info.path [loc.2] cousin = none := by
    simp [writeItem, fail]
  have mapFails (items : Sparse.Tree) (contains : cousin ∈ items) :
      items.mapM (writeItem calls writer.info.path [loc.2]) = none := by
    induction items with
    | nil => cases contains
    | cons item rest ih =>
      rcases List.mem_cons.mp contains with rfl | inRest
      · simp [List.mapM_cons, bad]
      · rw [List.mapM_cons, ih inRest]
        cases writeItem calls writer.info.path [loc.2] item <;> rfl
  simpa [ProtectedWrite.write, found, Sparse.Place.offsets, List.range_succ] using mapFails tree member


private theorem numeric_unique {items : Sparse.Tree}
    (nd : (items.map (fun i : Sparse.Item => i.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ items) (hb : b ∈ items) (same : a.info.tag = b.info.tag) : a = b := by
  induction items with
  | nil => cases ha
  | cons head tail ih =>
    have ⟨absent, tailNd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · apply (absent ?_).elim
      change a.info.tag ∈ tail.map (fun i : Sparse.Item => i.info.tag)
      rw [same]
      exact List.mem_map_of_mem hbTail
    · apply (absent ?_).elim
      change b.info.tag ∈ tail.map (fun i : Sparse.Item => i.info.tag)
      rw [← same]
      exact List.mem_map_of_mem haTail
    · exact ih tailNd haTail hbTail

private theorem lookup_nodup {s : Sparse.State} {loc : Location} {items : Sparse.Tree}
    (wf : Source.StateWF s) (tree : s.blocks loc.1 = some items) :
    (items.map (fun i : Sparse.Item => i.info.tag)).Nodup := by
  have look : s.blocks.layout loc.1 = some (items.map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, tree]
  simpa [List.map_map, Function.comp_def] using (wf.metadata.treeValid _ _ look).2.1

private theorem cousin_no_ancestor {item : Sparse.Item} {root via : Sparse.NumericTag}
    (cousin : accessRelation item.info.path [root, via] = .cousin) :
    ¬ item.info.path <+: [root, via] := by
  intro pref
  by_cases same : item.info.path = [root, via] <;> simp [accessRelation, same, pref] at cousin

private theorem stable_write {calls : List CallId} {tag : Tag} {off : Int} {item : Sparse.Item}
    (safe : DisabledCousinAt calls tag off item) :
    writeItem calls tag [off] item = some item := by
  obtain ⟨cousin, init, entry, safe⟩ := safe
  have access : writeAt calls tag item off = some ⟨init, .disabled⟩ := by
    rw [writeAt, foreign_write (by simp [cousin, Relation.isLocal])]
    rcases safe with rfl | inactive <;> simp [Sparse.Item.effective, *]
  rw [write_one access]
  congr 2
  funext k
  by_cases h : k = off <;> simp [h, entry]

private theorem alias_tag {aliases : Sparse.Tree} {call : CallId} {root via : Sparse.NumericTag}
    {re we : Sparse.Entries}
    (nd : ((rootItem root re :: retagItem root via call we :: aliases).map (fun i : Sparse.Item => i.info.tag)).Nodup) :
    root ≠ via ∧ ∀ item ∈ aliases, item.info.tag ≠ via := by
  have outer := List.nodup_cons.mp nd
  have inner := List.nodup_cons.mp outer.2
  exact ⟨fun eq => outer.1 (by simp [rootInfo, retagInfo, eq]),
    fun item mem eq => inner.1 (by
      have mapped : item.info.tag ∈ aliases.map (fun i : Sparse.Item => i.info.tag) :=
        List.mem_map_of_mem mem
      change item.info.tag = via at eq
      rw [eq] at mapped
      exact mapped)⟩

theorem aliased_write {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {aliases : Sparse.Tree}
    (wf : Source.StateWF s) (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (safe : ∀ item ∈ aliases, DisabledCousinAt s.calls [root, via] loc.2 item) :
    write (rootItem root re :: retagItem root via call we :: aliases) s.calls ⟨loc, via, 1⟩ =
      some (rootItem root re :: activateItem via loc.2 (retagItem root via call we) :: aliases) := by
  let a := rootItem root re
  let b := retagItem root via call we
  have ⟨ne, _⟩ := alias_tag (lookup_nodup wf tree)
  have core : [a, b].mapM (writeItem s.calls [root, via] [loc.2]) =
      some [a, activateItem via loc.2 b] := by
    have step := write_activation (s := s) (call := call) ne r w
    simpa [ProtectedWrite.write, a, b, rootInfo, retagInfo, ne, one_offsets, Sparse.ItemInfo.path,
      root_stays ne] using step
  have replay (items : Sparse.Tree) (part : items ⊆ aliases) :
      items.mapM (writeItem s.calls [root, via] [loc.2]) = some items := by
    induction items with
    | nil => rfl
    | cons head tail ih =>
      rw [List.mapM_cons, stable_write (safe head (part List.mem_cons_self)),
        ih (fun _ mem => part (List.mem_cons_of_mem _ mem))]
      rfl
  change write ([a, b] ++ aliases) s.calls ⟨loc, via, 1⟩ = _
  have find : ([a, b] ++ aliases).find? (fun item => item.info.tag == via) = some b := by
    simp [a, b, rootInfo, retagInfo, ne]
  unfold ProtectedWrite.write
  rw [find, one_offsets]
  change List.mapM (writeItem s.calls [root, via] [loc.2]) ([a, b] ++ aliases) = _
  rw [List.mapM_append, core, replay aliases (fun _ h => h)]
  rfl


private theorem split_items {r w item : Sparse.Item} {aliases : Sparse.Tree}
    (mem : item ∈ r :: w :: aliases) : item ∈ [r, w] ∨ item ∈ aliases :=
  List.mem_append.mp mem

private theorem reserved_entries {t s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {scalarRel : ScalarRel} {cell : Sparse.Place} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {rS wS rT wT : Sparse.Entries} {aliasesS aliasesT : Sparse.Tree}
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t) (allocated : (s.heap loc).isSome = true)
    (sTree : s.blocks loc.1 = some (rootItem root rS :: retagItem root via call wS :: aliasesS))
    (tTree : t.blocks loc.1 = some (rootItem root rT :: retagItem root via call wT :: aliasesT))
    (cousins : ∀ i ∈ aliasesS, accessRelation i.info.path [root, via] = .cousin)
    (clear : ∀ i ∈ aliasesS, (i.effective loc.2).init = .lazy ∨
      protectorActive s.calls i.info.protector = false) :
    rS loc.2 = some ⟨.initialized, .active⟩ ∧ wS loc.2 = some ⟨.initialized, .reserved false⟩ ∧
    rT loc.2 = some ⟨.initialized, .active⟩ ∧ wT loc.2 = some ⟨.initialized, .reserved false⟩ := by
  let rs := rootItem root rS
  let ws := retagItem root via call wS
  let rt := rootItem root rT
  let wt := retagItem root via call wT
  have rEntry : rS loc.2 = some ⟨.initialized, .active⟩ :=
    root_entry_of_heap (framed.wf.roots _ _ sTree rs (by simp [rs]) rfl) allocated
  have tEntry : rT loc.2 = some ⟨.initialized, .active⟩ :=
    root_entry_of_heap (wfT.roots _ _ tTree rt (by simp [rt]) rfl)
      ((framed.related.heapDomain loc).symm.trans allocated)
  have wEntry : wS loc.2 = some ⟨.initialized, .reserved false⟩ := by
    obtain ⟨tree, i, lookup, mem, path, _, entry⟩ := framed.frame.protectedEntry
    rw [sTree] at lookup
    cases lookup
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [rootInfo, Sparse.ItemInfo.path] at path
    rcases List.mem_cons.mp mem with rfl | mem
    · exact effective_of_initialized entry
    · exact (cousin_no_ancestor (cousins i mem) (path ▸ List.prefix_rfl)).elim
  let project := Sparse.Item.project loc.2
  let left := (rs :: ws :: aliasesS).map project
  let right := (rt :: wt :: aliasesT).map project
  have rel : TreeEqual s.calls .forwards left right := by
    have h := framed.related.blocks loc.1
    rw [sTree, tTree] at h
    exact h loc.2
  have live : protectorActive s.calls (some ⟨call, .strong⟩) = true := by
    have h : call ∈ s.calls := framed.related.calls ▸ framed.related.live call _ framed.frame.token
    simpa [protectorActive] using h
  have noDisabled (witness : Tag) : ¬ DisabledInPractice s.calls left [root, via] witness := by
    rintro ⟨node, mem, eq, ancestor, h⟩
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, rs, Sparse.Item.project, Sparse.Item.effective, rEntry] at h
      cases h
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, ws, Sparse.Item.project, Sparse.Item.effective, wEntry] at h
      cases h
    · exact cousin_no_ancestor (cousins item member) (by simpa [← eq, project, Sparse.Item.project] using ancestor)
  have notFrozen (witness : Tag) : ¬ FrozenInPractice left [root, via] witness := by
    rintro ⟨node, mem, eq, ancestor, h⟩
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, rs, Sparse.Item.project, Sparse.Item.effective, rEntry] at h
    rcases List.mem_cons.mp member with rfl | member
    · simp [project, ws, Sparse.Item.project, Sparse.Item.effective, wEntry] at h
    · exact cousin_no_ancestor (cousins item member) (by simpa [← eq, project, Sparse.Item.project] using ancestor)
  have notConflicted : ¬ PseudoConflicted s.calls left [root, via] false := by
    intro bad
    cases bad with
    | cousin node mem relation liveC _ initialized =>
      obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_cons.mp member with rfl | member
      · simp [project, rs, Sparse.Item.project, Sparse.ItemInfo.path, rootInfo, root_rel] at relation
      rcases List.mem_cons.mp member with rfl | member
      · simp [project, ws, Sparse.Item.project, Sparse.ItemInfo.path, retagInfo, accessRelation] at relation
      · rcases clear item member with lazy | inactive
        · change (item.effective loc.2).init = .initialized at initialized
          rw [lazy] at initialized
          cases initialized
        · change protectorActive s.calls item.info.protector = true at liveC
          rw [inactive] at liveC
          cases liveC
  have writer := (rel.permissions (project ws) (by simp [left]) (project wt) (by simp [right]) rfl).2
  have permission : PermEqUpTo s.calls left right [root, via] (some ⟨call, .strong⟩) .forwards
      ⟨.initialized, .reserved false⟩ (wt.effective loc.2) := by
    simpa [project, Sparse.Item.project, Sparse.Item.effective, Sparse.ItemInfo.path, retagInfo, ws, wEntry] using writer
  refine ⟨rEntry, wEntry, tEntry, effective_of_initialized (item := wt) ?_⟩
  generalize wt.effective loc.2 = value at permission ⊢
  cases permission with
  | refl => rfl
  | pseudo _ _ h _ => exact (notConflicted h).elim
  | postProtector _ _ _ inactive => simp [live] at inactive
  | disabledParent witness h _ _ => exact (noDisabled witness h).elim
  | frozenParent witness _ _ _ h => exact (notFrozen witness h).elim
  | directional _ h => cases h

private theorem not_head {i : Sparse.Item} {root via : Sparse.NumericTag}
    (cousin : accessRelation i.info.path [root, via] = .cousin) :
    i.info.path ≠ [root] ∧ i.info.path ≠ [root, via] := by
  constructor <;> intro eq
  · rw [eq, root_rel] at cousin
    cases cousin
  · simp [eq, accessRelation] at cousin

private def RuntimeHead (program : Program) : Source.HeadRelation :=
  fun e s e' s' fs => OpenCall.Head program e s e' s' fs ∨
    SuffixHead e s e' s' fs ∨ LoadHead e s e' s' fs

private theorem runtime_bounds (program : Program) : Source.HeadBounds (RuntimeHead program) := by
  refine ⟨fun step => Or.inr (Or.inr (.copyBind step)), ?_⟩
  intro e s e' s' fs step
  rcases step with step | (step | step) | step
  · cases step with
    | pure rule =>
      cases rule with
      | callPS => exact Or.inr (.call _ _)
      | refPS => exact Or.inr (.ref _)
      | casePS => exact Or.inr (.caseE ..)
      | letPS result => exact Or.inl (.bind result)
    | write => exact Or.inr (.write _ _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ =>
      cases exp with
      | writeBS => exact Or.inr (.write _ _)
      | deallocBS => exact Or.inr (.free _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ => cases exp; exact Or.inr (.endCall _)
  · cases step with
    | copyBind copy => exact Or.inl copy
    | derefPS => exact Or.inr (.deref _ _ _)

private theorem runtime_prim {program : Program} {s s' : Sparse.State} {e : Source.Expr}
    {next : Thread} (step : Step program s e next s') :
    ∃ out, Source.PrimStep (RuntimeHead program) e s out s' [] ∧ next = asThread out := by
  rcases step with ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩ |
    ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩ | ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inl rule⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inl rule)⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inr rule)⟩, rfl⟩

private theorem literal_store_step_inv {program : Program} {s s' : Sparse.State} {p : Sparse.Place}
    {v : Int} {rest : Source.Expr} {next : Thread}
    (step : Step program s (seq (.write (.place p) (.val [.integer v])) rest) next s') :
    next = .inl (seq (.val [.poison]) rest) ∧
    p.size = 1 ∧ (s.heap p.location).isSome = true ∧
    ∃ old new, s.blocks p.location.1 = some old ∧ ProtectedWrite.write old s.calls p = some new ∧
      s' = {OpenCall.overwrite s p.location (.integer v) with
        blocks := replaceBlock s.blocks p.location.1 new} := by
  obtain ⟨out, prim, rfl⟩ := runtime_prim step
  have running : (Expr.write (.place p) (.val [Sparse.Scalar.integer v]) : Source.Expr).toResult = none := rfl
  obtain ⟨nextRhs, _, writeStep, rfl⟩ :=
    ((Source.prim_step_let_iff (runtime_bounds program) none _ rest out s s' []).mp prim).resolve_left
      (by simp [running])
  obtain ⟨frames, a, b, input, output, rule⟩ := writeStep
  have base : ∃ result, nextRhs = result ∧
      RuntimeHead program (.write (.place p) (.val [.integer v])) s result s' [] := by
    rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
    · exact ⟨b, output, input ▸ rule⟩
    · have fill : Source.fill (inner.concat frame) a = frame.fill (Source.fill inner a) := by
        rw [List.concat_eq_append]
        exact List.foldl_append
      rw [fill] at input
      have result : (Source.fill inner a).toResult ≠ none := by
        cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.write.injEq] at input
        · rw [← input.1]
          exact nofun
        · rw [← input.2]
          exact nofun
      exact (result (Source.prim_step_result_stuck (runtime_bounds program)
        ⟨inner, a, b, rfl, rfl, rule⟩)).elim
  obtain ⟨result, rfl, base⟩ := base
  generalize eq : (Expr.write (.place p) (.val [Sparse.Scalar.integer v]) : Source.Expr) = redex at base
  rcases base with base | (base | base) | base
  · cases base with
    | pure pureRule => cases pureRule <;> contradiction
    | write size allocated lookup access =>
      obtain ⟨h, value⟩ := Expr.write.inj eq
      cases h
      cases value
      exact ⟨rfl, size, by simp [allocated], _, _, lookup, access, rfl⟩
  · cases base with
    | letPS => contradiction
    | headImpure ex bor =>
      cases ex with
      | writeBS allocated =>
        obtain ⟨place, value⟩ := Expr.write.inj eq
        cases place
        have zero : v = 0 := by simpa using value
        subst v
        cases bor with
        | writeIS lookup access => exact ⟨rfl, rfl, allocated, _, _, lookup, access, rfl⟩
      | deallocBS => contradiction
  · cases base with
    | letPS => contradiction
    | headImpure ex _ => cases ex <;> contradiction
  · cases base with
    | copyBind copyRule => cases copyRule <;> contradiction
    | derefPS => contradiction

theorem literal_store_step_iff {program : Program} {s s' : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {v : Int} {rest : Source.Expr} {next : Thread} :
    Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) next s' ↔
    next = .inl (seq (.val [.poison]) rest) ∧ (s.heap loc).isSome = true ∧
    ∃ old new, s.blocks loc.1 = some old ∧ ProtectedWrite.write old s.calls ⟨loc, via, 1⟩ = some new ∧
      s' = {OpenCall.overwrite s loc (.integer v) with blocks := replaceBlock s.blocks loc.1 new} := by
  constructor
  · intro step
    obtain ⟨out, _, allocated, write⟩ := literal_store_step_inv step
    exact ⟨out, allocated, write⟩
  · rintro ⟨rfl, allocated, old, new, tree, access, rfl⟩
    obtain ⟨value, heap⟩ := Option.isSome_iff_exists.mp allocated
    exact Or.inl ⟨_, ⟨[.letRhs none rest], _, _, rfl, rfl, .write rfl heap tree access⟩, rfl⟩

theorem literal_store_reducible_iff {program : Program} {s : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {v : Int} {rest : Source.Expr} :
    Concurrent.Reducible (Step program) s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) ↔
    (s.heap loc).isSome = true ∧ ∃ old new, s.blocks loc.1 = some old ∧
      ProtectedWrite.write old s.calls ⟨loc, via, 1⟩ = some new := by
  constructor
  · rintro ⟨next, state, step⟩
    obtain ⟨_, allocated, old, new, tree, access, _⟩ := literal_store_step_iff.mp step
    exact ⟨allocated, old, new, tree, access⟩
  · rintro ⟨allocated, old, new, tree, access⟩
    exact ⟨_, _, literal_store_step_iff.mpr ⟨rfl, allocated, old, new, tree, access, rfl⟩⟩

theorem literal_store_deterministic {program : Program} {s s₁ s₂ : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {v : Int} {rest : Source.Expr} {next₁ next₂ : Thread}
    (first : Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) next₁ s₁)
    (second : Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) next₂ s₂) :
    next₁ = next₂ ∧ s₁ = s₂ := by
  obtain ⟨rfl, _, old, new, tree, access, rfl⟩ := literal_store_step_iff.mp first
  obtain ⟨rfl, _, old', new', tree', access', rfl⟩ := literal_store_step_iff.mp second
  rw [tree] at tree'
  cases tree'
  rw [access] at access'
  cases access'
  exact ⟨rfl, rfl⟩

private theorem write_excludes_blocker {tree out : Sparse.Tree} {calls : List CallId} {loc : Location}
    {via : Sparse.NumericTag} {writer cousin : Sparse.Item}
    (access : ProtectedWrite.write tree calls ⟨loc, via, 1⟩ = some out)
    (found : tree.find? (fun item => item.info.tag == via) = some writer)
    (member : cousin ∈ tree) (foreign : (accessRelation cousin.info.path writer.info.path).isLocal = false) :
    (cousin.effective loc.2).init = .lazy ∨ protectorActive calls cousin.info.protector = false := by
  cases hi : (cousin.effective loc.2).init with
  | lazy => exact Or.inl rfl
  | initialized =>
    cases live : protectorActive calls cousin.info.protector with
    | false => exact Or.inr rfl
    | true =>
      rw [write_blocked found member foreign hi live] at access
      cases access

theorem source_store_of_safe {program : Program} {scalarRel : ScalarRel} {view : HeapletView}
    {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag} {cell : Sparse.Place}
    {loc : Location} {t : Sparse.State} {source : Pool} {i : Nat}
    (argG : Source.Result)
    (atAfterF : source.threads[i]? = some (asThread (OpenCall.afterF cell call argG false)))
    (safe : Concurrent.PoolSafe (Step program) source)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false)
      t source.state)
    (size : cell.size = 1) (cleanup : LocalCleanup t source.state loc cell.location cell.tag) :
    let rest := seq (OpenCall.callExpr "g" argG) (OpenCall.afterG cell call false)
    let redex := seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10])) rest
    Concurrent.PoolSteps (Step program) source [i, i] (source.replace i (.inl redex) source.state) ∧
    (source.state.heap loc).isSome = true ∧
    ∃ old new, source.state.blocks loc.1 = some old ∧
      ProtectedWrite.write old source.state.calls ⟨loc, via, 1⟩ = some new ∧
      ∀ {writer cousin}, old.find? (fun item => item.info.tag == via) = some writer →
        cousin ∈ old → (accessRelation cousin.info.path writer.info.path).isLocal = false →
        (cousin.effective loc.2).init = .lazy ∨ protectorActive source.state.calls cousin.info.protector = false := by
  dsimp only
  obtain ⟨_, read⟩ := local_reads framed.related framed.wf size cleanup
  have loads := trace_steps (framed_load (program := program) (v := 10)
    (rest := seq (OpenCall.callExpr "g" argG) (OpenCall.afterG cell call false))
    size framed.frame.sourcePointer read .refl)
  have run := loads.toPool atAfterF
  have bound : i < source.threads.length := List.getElem?_eq_some_iff.mp atAfterF |>.choose
  let redex := seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10]))
    (seq (OpenCall.callExpr "g" argG) (OpenCall.afterG cell call false))
  have lookup : (source.replace i (.inl redex) source.state).threads[i]? = some (.inl redex) := by
    simp [Concurrent.Pool.replace, bound]
  obtain ⟨next, s', step⟩ := safe run lookup
  obtain ⟨_, allocated, old, new, tree, access, _⟩ := literal_store_step_iff.mp step
  exact ⟨run, allocated, old, new, tree, access, write_excludes_blocker access⟩

theorem source_after_f_blocked {program : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {via : Sparse.NumericTag}
    {root : Sparse.NumericTag} {cell : Sparse.Place} {loc : Location} {t s : Sparse.State}
    {tree : Sparse.Tree} {writer cousin : Sparse.Item} (argG : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc
      (.reserved false) t s)
    (size : cell.size = 1) (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (treeAt : s.blocks loc.1 = some tree)
    (found : tree.find? (fun item => item.info.tag == via) = some writer)
    (member : cousin ∈ tree) (foreign : (accessRelation cousin.info.path writer.info.path).isLocal = false)
    (initialized : (cousin.effective loc.2).init = .initialized)
    (live : protectorActive s.calls cousin.info.protector = true) :
    let redex := seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10]))
      (seq (OpenCall.callExpr "g" argG) (OpenCall.afterG cell call false))
    Concurrent.LocalSteps (Step program) 2 (asThread (OpenCall.afterF cell call argG false)) s
      (.inl redex) s ∧ (∀ next s', ¬ Step program s redex next s') := by
  dsimp only
  obtain ⟨_, read⟩ := local_reads framed.related framed.wf size cleanup
  refine ⟨trace_steps (framed_load size framed.frame.sourcePointer read .refl), ?_⟩
  intro next s' step
  obtain ⟨_, _, _, old, new, lookup, access, _⟩ := literal_store_step_inv step
  rw [treeAt] at lookup
  cases lookup
  rw [write_blocked found member foreign initialized live] at access
  cases access


private theorem cousin_update_root {root via : Sparse.NumericTag} {off : Int} {re : Sparse.Entries} :
    activateCousinItem root via off (rootItem root re) = rootItem root re := by
  simp [activateCousinItem, rootInfo]

private theorem cousin_update_writer {root via : Sparse.NumericTag} {off : Int} {call : CallId}
    {we : Sparse.Entries} (distinct : root ≠ via) :
    activateCousinItem root via off (retagItem root via call we) =
      activateItem via off (retagItem root via call we) := by
  simp [activateCousinItem, retagInfo, Ne.symm distinct]

private theorem cousin_update_info (root via : Sparse.NumericTag) (off : Int) (i : Sparse.Item) :
    (activateCousinItem root via off i).info = i.info := by
  unfold activateCousinItem
  split
  · rfl
  · split
    · exact activate_info _ _ _
    · rfl

private theorem cousin_update_other (root via : Sparse.NumericTag) (i : Sparse.Item) {off k : Int}
    (other : k ≠ off) :
    (activateCousinItem root via off i).effective k = i.effective k := by
  unfold activateCousinItem
  split
  · rfl
  · split
    · exact activate_at_other _ _ other
    · simp [Sparse.Item.effective, other]

private theorem cousin_update_at {i : Sparse.Item} {root via : Sparse.NumericTag} {off : Int}
    (notRoot : i.info.tag ≠ root) (notWriter : i.info.tag ≠ via) :
    (activateCousinItem root via off i).effective off = cousinResult (i.effective off) := by
  simp [activateCousinItem, notRoot, notWriter, Sparse.Item.effective]

private theorem cousin_tags {aliases : Sparse.Tree} {call : CallId} {root via : Sparse.NumericTag}
    {re we : Sparse.Entries}
    (nd : ((rootItem root re :: retagItem root via call we :: aliases).map
      (fun i : Sparse.Item => i.info.tag)).Nodup) :
    root ≠ via ∧ ∀ item ∈ aliases, item.info.tag ≠ root ∧ item.info.tag ≠ via := by
  have distinct := alias_tag nd
  refine ⟨distinct.1, fun i mem => ⟨?_, distinct.2 _ mem⟩⟩
  intro eq
  have same : i = rootItem root re :=
    numeric_unique nd (by simp [mem]) (by simp) eq
  have notMem := (List.nodup_cons.mp nd).1
  apply notMem
  exact List.mem_map_of_mem (List.mem_cons_of_mem _ (same ▸ mem))

private theorem cousin_perm_ne_active (p : LazyPermission) : (cousinResult p).permission ≠ .active := by
  simp only [cousinResult]
  split <;> simp

private theorem cousin_perm_valid (p : LazyPermission) :
    (cousinResult p).permission = .disabled ∨ (cousinResult p).permission = .reservedIM := by
  unfold cousinResult
  split <;> simp

private theorem cousin_write_at {calls : List CallId} {root via : Sparse.NumericTag} {off : Int}
    {item : Sparse.Item} (valid : item.Valid) (cousin : accessRelation item.info.path [root, via] = .cousin)
    (clear : (item.effective off).init = .lazy ∨ protectorActive calls item.info.protector = false) :
    writeAt calls [root, via] item off = some (cousinResult (item.effective off)) := by
  rw [writeAt, foreign_write (by simp [cousin, Relation.isLocal])]
  by_cases im : (item.effective off).permission = .reservedIM
  · have noProt : item.info.protector = none :=
      Option.not_isSome_iff_eq_none.mp fun has => valid.reservedIM off (by simpa using has) im
    simp [noProt, protectorActive, cousinResult, im]
  · rcases clear with lazy | inactive
    · simp [lazy, cousinResult, im]
    · simp [inactive, cousinResult, im]

private theorem cousin_writer_found {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries} {tail : Sparse.Tree} (distinct : root ≠ via) :
    (rootItem root re :: retagItem root via call we :: tail).find? (fun item => item.info.tag == via) =
      some (retagItem root via call we) := by
  simp [rootInfo, retagInfo, distinct]

theorem cousin_write {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {tail : Sparse.Tree}
    (wf : Source.StateWF s) (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: tail))
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (cousins : ∀ i ∈ tail, accessRelation i.info.path [root, via] = .cousin)
    (clear : ∀ i ∈ tail, (i.effective loc.2).init = .lazy ∨ protectorActive s.calls i.info.protector = false) :
    write (rootItem root re :: retagItem root via call we :: tail) s.calls ⟨loc, via, 1⟩ =
      some ((rootItem root re :: retagItem root via call we :: tail).map (activateCousinItem root via loc.2)) := by
  let a := rootItem root re
  let b := retagItem root via call we
  let update := activateCousinItem root via loc.2
  obtain ⟨distinct, tags⟩ := cousin_tags (lookup_nodup wf tree)
  have head : [a, b].mapM (writeItem s.calls [root, via] [loc.2]) = some ([a, b].map update) := by
    have step := write_activation (s := s) (call := call) distinct r w
    simpa [ProtectedWrite.write, a, b, update, rootInfo, retagInfo, distinct, one_offsets,
      Sparse.ItemInfo.path, root_stays distinct, cousin_update_root, cousin_update_writer distinct] using step
  have suffix (items : Sparse.Tree) (part : items ⊆ tail) :
      items.mapM (writeItem s.calls [root, via] [loc.2]) = some (items.map update) := by
    induction items with
    | nil => rfl
    | cons i items ih =>
      have mem := part (a := i) List.mem_cons_self
      have valid := wf.items _ _ tree i (by simp [mem])
      have access := cousin_write_at valid (cousins i mem) (clear i mem)
      obtain ⟨nr, nw⟩ := tags i mem
      rw [List.mapM_cons, write_one access, ih (fun _ h => part (List.mem_cons_of_mem _ h))]
      simp [update, activateCousinItem, nr, nw]
  change write ([a, b] ++ tail) s.calls ⟨loc, via, 1⟩ = _
  have find : ([a, b] ++ tail).find? (fun item => item.info.tag == via) = some b :=
    cousin_writer_found distinct
  unfold ProtectedWrite.write
  rw [find, one_offsets]
  change List.mapM (writeItem s.calls [root, via] [loc.2]) ([a, b] ++ tail) = _
  rw [List.mapM_append, head, suffix tail (fun _ h => h)]
  rfl

private theorem related_item {s t : Sparse.State} {loc : Location} {left right : Sparse.Tree}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (sTree : s.blocks loc.1 = some left) (tTree : t.blocks loc.1 = some right)
    {b : Sparse.Item} (mb : b ∈ right) :
    ∃ a ∈ left, a.info.path = b.info.path ∧ a.info.protector = b.info.protector ∧
      (a.effective loc.2).init = (b.effective loc.2).init := by
  have h := related loc.1
  rw [sTree, tTree] at h
  have rel := h loc.2
  let p := Sparse.Item.project loc.2
  have mapped : ((p b).tag, (p b).protector) ∈
      (right.map p).map (fun node => (node.tag, node.protector)) :=
    List.mem_map_of_mem (List.mem_map_of_mem mb)
  rw [← rel.metadata] at mapped
  obtain ⟨a', ma', eq⟩ := List.mem_map.mp mapped
  obtain ⟨a, ma, rfl⟩ := List.mem_map.mp ma'
  have path : a.info.path = b.info.path := congrArg Prod.fst eq
  have prot : a.info.protector = b.info.protector := congrArg Prod.snd eq
  have perm := (rel.permissions (p a) (List.mem_map_of_mem ma) (p b) (List.mem_map_of_mem mb) path).2
  exact ⟨a, ma, path, prot, init_of_related perm⟩


private theorem cousin_other_block (s : Sparse.State) (loc : Location) (root via : Sparse.NumericTag)
    (v : Int) {b : Block} (other : b ≠ loc.1) :
    (activatedCousinState s loc root via v).blocks b = s.blocks b := by
  simp [activatedCousinState, other]

private theorem cousin_changed_block {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {v : Int} {old : Sparse.Tree} (tree : s.blocks loc.1 = some old) :
    (activatedCousinState s loc root via v).blocks loc.1 =
      some (old.map (activateCousinItem root via loc.2)) := by
  simp [activatedCousinState, tree]

private theorem cousin_other_tree {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {v : Int} {b : Block} {old out : Sparse.Tree} (tree : s.blocks loc.1 = some old)
    (found : (activatedCousinState s loc root via v).blocks b = some out) :
    (b = loc.1 ∧ out = old.map (activateCousinItem root via loc.2)) ∨
      (b ≠ loc.1 ∧ s.blocks b = some out) := by
  by_cases same : b = loc.1
  · subst b
    exact Or.inl ⟨rfl, Option.some.inj (found.symm.trans (cousin_changed_block tree))⟩
  · exact Or.inr ⟨same, (cousin_other_block s loc root via v same).symm.trans found⟩

private theorem cousin_head_value {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {off : Int} (distinct : root ≠ via) (r : re off = some ⟨.initialized, .active⟩)
    {item : Sparse.Item} (mem : item ∈ [rootItem root re, retagItem root via call we]) :
    (activateCousinItem root via off item).effective off = ⟨.initialized, .active⟩ := by
  rcases List.mem_cons.mp mem with rfl | h
  · simp [cousin_update_root, Sparse.Item.effective, r]
  · obtain rfl := List.mem_singleton.mp h
    rw [cousin_update_writer distinct, writer_active]

private theorem cousin_keeps_init {root via : Sparse.NumericTag} {call : CallId} {re we : Sparse.Entries}
    {aliases : Sparse.Tree} {off : Int} (distinct : root ≠ via)
    (tags : ∀ i ∈ aliases, i.info.tag ≠ root ∧ i.info.tag ≠ via)
    (w : we off = some ⟨.initialized, .reserved false⟩)
    {item : Sparse.Item} (member : item ∈ rootItem root re :: retagItem root via call we :: aliases) (k : Int) :
    ((activateCousinItem root via off item).effective k).init = (item.effective k).init := by
  by_cases here : k = off
  · subst k
    rcases split_items member with head | tail
    · rcases List.mem_cons.mp head with rfl | h
      · rw [cousin_update_root]
      · obtain rfl := List.mem_singleton.mp h
        rw [cousin_update_writer distinct]
        exact keeps_init distinct w head off
    · obtain ⟨nr, nw⟩ := tags _ tail
      rw [cousin_update_at nr nw]
      rfl
  · rw [cousin_update_other root via _ here]

private theorem updated_cousin_valid {root via : Sparse.NumericTag} {off : Int} {i : Sparse.Item}
    (noRoot : i.info.tag ≠ root) (noWriter : i.info.tag ≠ via) (valid : i.Valid) :
    (activateCousinItem root via off i).Valid := by
  have entry (k : Int) : (activateCousinItem root via off i).entries k =
      if k = off then some (cousinResult (i.effective off)) else i.entries k := by
    simp [activateCousinItem, noRoot, noWriter]
  obtain ⟨support, covers⟩ := valid.finite
  refine ⟨⟨off :: support, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k mem
    by_cases h : k = off
    · simp [h]
    · exact List.mem_cons_of_mem _ (covers k (by simpa [entry, h] using mem))
  · rw [cousin_update_info]
    exact valid.defaultValid
  · intro k prot
    rw [cousin_update_info] at prot
    by_cases h : k = off
    · subst k
      rw [cousin_update_at noRoot noWriter]
      simp [cousinResult, valid.reservedIM off prot]
    · rw [cousin_update_other root via _ h]
      exact valid.reservedIM k prot
  · intro k p hp
    by_cases h : k = off
    · subst k
      simp only [entry, ↓reduceIte] at hp
      cases hp
      intro a
      exact (cousin_perm_ne_active _ a).elim
    · exact valid.initialized k p (by simpa [entry, h] using hp)
  · intro k p hp nd
    rw [cousin_update_info] at nd ⊢
    by_cases h : k = off
    · subst k
      simp only [entry, ↓reduceIte] at hp
      cases hp
      by_cases im : (i.effective off).permission = .reservedIM
      · have reach : Sparse.permissionReaches i.info.defaultPerm (i.effective off).permission := by
          cases old : i.entries off with
          | none =>
            simp [Sparse.Item.effective, old] at im ⊢
            rw [im]
            trivial
          | some p =>
            simpa [Sparse.Item.effective, old] using valid.reachable off p old nd
        simpa [cousinResult, im] using reach
      · cases i.info.defaultPerm <;> simp [cousinResult, im, Sparse.permissionReaches]
    · exact valid.reachable k p (by simpa [entry, h] using hp) nd


private theorem cousin_wf {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {aliases : Sparse.Tree} {v : Int}
    (wf : Source.StateWF s) (allocated : (s.heap loc).isSome = true)
    (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (clear : ∀ item ∈ aliases, (item.effective loc.2).init = .lazy ∨
      protectorActive s.calls item.info.protector = false) :
    Source.StateWF (activatedCousinState s loc root via v) := by
  let next := activatedCousinState s loc root via v
  let nodes := rootItem root re :: retagItem root via call we :: aliases
  let a := rootItem root re
  let b := retagItem root via call we
  let update := activateCousinItem root via loc.2
  have tags := lookup_nodup wf tree
  have ⟨distinct, neq⟩ := cousin_tags tags
  have absent (l : Location) : next.heap l = none ↔ s.heap l = none := by
    have h := overwrite_domain s loc v allocated l
    change (next.heap l).isSome = (s.heap l).isSome at h
    simp only [← Option.not_isSome_iff_eq_none, h]
  have rootHeap (k : Block) (item : Sparse.Item) (old : Source.rootHeap s k item) :
      Source.rootHeap next k item := by
    intro off
    have h := old off
    generalize item.entries off = entry at h ⊢
    cases entry with
    | none => exact (absent _).mpr h
    | some p =>
      obtain ⟨init, perm⟩ := p
      cases init <;> cases perm <;> first
        | exact h
        | exact (absent _).mpr h
        | exact (mt (absent _).mp h)
  have parentOld {p c : Sparse.Item} (mp : p ∈ nodes) (mc : c ∈ nodes)
      (parent : Source.childOrSelf (update p) (update c)) : Source.childOrSelf p c := by
    rcases parent with equal | ancestor
    · have same := congrArg (fun i : Sparse.Item => i.info.tag) equal
      exact Or.inl (numeric_unique tags mp mc (by simpa only [update, cousin_update_info] using same))
    · exact Or.inr (by simpa only [update, cousin_update_info] using ancestor)
  have parentHead {p c : Sparse.Item} (mp : p ∈ nodes) (mc : c ∈ [a, b])
      (parent : Source.childOrSelf p c) : p ∈ [a, b] := by
    rcases parent with rfl | ancestor
    · exact mc
    · rcases List.mem_cons.mp mc with rfl | h
      · simp [a, rootInfo] at ancestor
      · have eq : c = b := List.mem_singleton.mp h
        subst c
        have same : p.info.tag = a.info.tag := by simpa [a, b, rootInfo, retagInfo] using ancestor
        rw [numeric_unique tags mp (by simp [a]) same]
        simp
  have aliasAt (i : Sparse.Item) (mem : i ∈ aliases) :
      (update i).effective loc.2 = cousinResult (i.effective loc.2) :=
    cousin_update_at (neq i mem).1 (neq i mem).2
  have activeHead {i : Sparse.Item} (mi : i ∈ nodes)
      (active : ((update i).effective loc.2).permission = .active) : i ∈ [a, b] := by
    rcases split_items mi with head | tail
    · exact head
    · rw [aliasAt i tail] at active
      exact (cousin_perm_ne_active _ active).elim
  have protectedHead {i : Sparse.Item} (mi : i ∈ nodes) (initialized : (i.effective loc.2).init = .initialized)
      (live : protectorActive s.calls i.info.protector = true) : i ∈ [a, b] := by
    rcases split_items mi with head | tail
    · exact head
    · rcases clear i tail with lazy | inactive
      · rw [lazy] at initialized
        cases initialized
      · rw [inactive] at live
        cases live
  have layout : next.blocks.layout = s.blocks.layout := by
    funext block
    by_cases here : block = loc.1
    · subst block
      change (activatedCousinState s loc root via v).blocks.layout loc.1 = s.blocks.layout loc.1
      simp [Sparse.Blocks.layout, cousin_changed_block (v := v) (root := root) (via := via) tree,
        tree, List.map_map, Function.comp_def, cousin_update_info]
    · simp [Sparse.Blocks.layout, cousin_other_block s loc root via v here, next]
  refine {
    metadata := ?_
    items := ?_
    roots := ?_
    moreInit := ?_
    moreActive := ?_
    protectedParents := ?_
    noActiveCousins := ?_ }
  · change Sparse.MetadataValid next.blocks.layout next.heap s.calls s.nextTag s.nextCall
    rw [layout]
    obtain ⟨keys, covers⟩ := wf.metadata.heapFinite
    exact { wf.metadata with
      heapFinite := ⟨keys, fun l h => covers l (mt (absent l).mpr h)⟩
      sameBlocks := fun k => (wf.metadata.sameBlocks k).trans
        (exists_congr fun off => not_congr (absent (k, off)).symm) }
  · intro k out h item mem
    rcases cousin_other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨prior, member, rfl⟩ := List.mem_map.mp mem
      have valid := wf.items _ _ tree prior member
      rcases List.mem_cons.mp member with rfl | member
      · rwa [cousin_update_root]
      rcases List.mem_cons.mp member with rfl | member
      · rw [cousin_update_writer distinct]
        exact updated_valid valid
      · exact updated_cousin_valid (neq _ member).1 (neq _ member).2 valid
    · exact wf.items _ _ old item mem
  · intro k out h item mem anc
    rcases cousin_other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨prior, member, rfl⟩ := List.mem_map.mp mem
      rw [cousin_update_info] at anc
      have oldRoot := wf.roots _ _ tree prior member anc
      rcases List.mem_cons.mp member with rfl | member
      · rw [cousin_update_root]
        exact rootHeap _ _ oldRoot
      rcases List.mem_cons.mp member with rfl | member
      · simp [retagInfo] at anc
      · have intern := wf.metadata.treeValid loc.1
          (nodes.map Sparse.Item.info) (by simp [nodes, Sparse.Blocks.layout, tree])
        obtain ⟨actual, hactual, _, _, _, rooted⟩ := intern.2.2.1
        have areRoot := rooted prior.info (List.mem_map_of_mem (by simp [nodes, member]))
        have firstRoot := rooted a.info (List.mem_map_of_mem (by simp [nodes, a]))
        rcases areRoot with same | child
        · rcases firstRoot with first | child
          · exact ((neq prior member).1 (congrArg Sparse.ItemInfo.tag (same.trans first.symm))).elim
          · simp [a, rootInfo] at child
        · rw [anc] at child
          cases child
    · exact rootHeap _ _ (wf.roots _ _ old item mem anc)
  · intro k out h p mp c mc parent off initialized
    rcases cousin_other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [cousin_keeps_init distinct neq w hc off] at initialized
      rw [cousin_keeps_init distinct neq w hp off]
      exact wf.moreInit _ _ tree p hp c hc (parentOld hp hc parent) _ initialized
    · exact wf.moreInit _ _ old p mp c mc parent _ initialized
  · intro k out h p mp c mc parent off active
    rcases cousin_other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      have prior := parentOld hp hc parent
      by_cases here : off = loc.2
      · subst off
        rw [cousin_head_value distinct r (parentHead hp (activeHead hc active) prior)]
      · rw [cousin_update_other root via c here] at active
        rw [cousin_update_other root via p here]
        exact wf.moreActive _ _ tree p hp c hc prior _ active
    · exact wf.moreActive _ _ old p mp c mc parent _ active
  · intro k out h p mp c mc parent off initialized live
    rcases cousin_other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [cousin_keeps_init distinct neq w hc off] at initialized
      rw [cousin_update_info] at live
      have prior := parentOld hp hc parent
      by_cases here : off = loc.2
      · subst off
        simp [cousin_head_value distinct r (parentHead hp (protectedHead hc initialized live) prior)]
      · rw [cousin_update_other root via p here]
        exact wf.protectedParents _ _ tree p hp c hc prior _ initialized live
    · exact wf.protectedParents _ _ old p mp c mc parent _ initialized live
  · intro k out h p mp c mc cousin off init active
    rcases cousin_other_tree tree h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mc
      rw [cousin_update_info, cousin_update_info] at cousin
      by_cases here : off = loc.2
      · subst off
        have hcHead := activeHead hc active
        rcases split_items hp with head | tail
        · exact pair_paths head hcHead cousin
        · unfold Source.activeOrProtectedInit at init
          rw [cousin_update_info, aliasAt p tail] at init
          obtain hp' | ⟨h, hi⟩ := init
          · exact cousin_perm_ne_active _ hp'
          have live : protectorActive s.calls p.info.protector = true := by
            change (protectorActive s.calls p.info.protector = true ∨ _ ∨ _ ∨ _) at h
            rcases cousin_perm_valid (p.effective loc.2) with disabled | im
            · simpa [disabled] using h
            · simpa [im] using h
          rcases List.mem_cons.mp (protectedHead hp hi live) with equal | last
          · exact (neq p tail).1 (congrArg (fun i : Sparse.Item => i.info.tag) equal)
          · exact (neq p tail).2 (congrArg (fun i : Sparse.Item => i.info.tag) (List.mem_singleton.mp last))
      · unfold Source.activeOrProtectedInit at init
        rw [cousin_update_info, cousin_update_other root via p here] at init
        rw [cousin_update_other root via c here] at active
        exact wf.noActiveCousins _ _ tree p hp c hc cousin off init active
    · exact wf.noActiveCousins _ _ old p mp c mc cousin off init active



private theorem pseudo_not_im {calls : List CallId} {tree : Tree} {tag : Tag} {p : Permission}
    (h : PseudoDisabled calls tree tag p) : p ≠ .reservedIM := by
  cases h with
  | disabled => simp
  | cousin _ _ _ _ _ _ different => exact different

private theorem im_same_or_disabled {calls : List CallId} {left right : Tree} {tag : Tag}
    {prot : Option Protector} {p q : LazyPermission}
    (h : PermEqUpTo calls left right tag prot .forwards p q) :
    (p.permission = .reservedIM ↔ q.permission = .reservedIM) ∨
      ∃ witness, DisabledInPractice calls left tag witness ∧ DisabledInPractice calls right tag witness := by
  cases h with
  | refl => exact Or.inl Iff.rfl
  | pseudo => exact Or.inl (by simp)
  | postProtector => exact Or.inl (by simp)
  | pseudoDisabled left right => exact Or.inl (by simp [pseudo_not_im left, pseudo_not_im right])
  | disabledParent witness hl hr _ => exact Or.inr ⟨witness, hl, hr⟩
  | frozenParent => exact Or.inl (by simp)
  | directional _ drift =>
    cases drift <;> exact Or.inl (by simp)

private theorem disabled_after_cousins {calls : List CallId} {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries} {aliases : Sparse.Tree} {off : Int} {tag witness : Tag}
    (tags : ∀ i ∈ aliases, i.info.tag ≠ root ∧ i.info.tag ≠ via)
    (r : re off = some ⟨.initialized, .active⟩) (w : we off = some ⟨.initialized, .reserved false⟩)
    (disabled : DisabledInPractice calls
      ((rootItem root re :: retagItem root via call we :: aliases).map (Sparse.Item.project off)) tag witness) :
    DisabledInPractice calls
      (((rootItem root re :: retagItem root via call we :: aliases).map
        (activateCousinItem root via off)).map (Sparse.Item.project off)) tag witness := by
  obtain ⟨node, mem, eq, parent, rule⟩ := disabled
  obtain ⟨i, mi, rfl⟩ := List.mem_map.mp mem
  let update := activateCousinItem root via off
  refine ⟨(update i).project off, List.mem_map_of_mem (List.mem_map_of_mem mi), ?_, parent, ?_⟩
  · simpa only [Sparse.Item.project, update, cousin_update_info] using eq
  change IsDisabled calls _ witness ((update i).effective off)
  rcases split_items mi with head | alias
  · rcases List.mem_cons.mp head with rfl | h
    · simp [Sparse.Item.project, Sparse.Item.effective, r] at rule
      cases rule
    · obtain rfl := List.mem_singleton.mp h
      simp [Sparse.Item.project, Sparse.Item.effective, w] at rule
      cases rule
  · rw [show (update i).effective off = _ from cousin_update_at (tags i alias).1 (tags i alias).2]
    change IsDisabled _ _ _ (cousinResult (i.project off).perm)
    generalize (i.project off).perm = oldPerm at rule ⊢
    cases rule with
    | initialized =>
      simp only [cousinResult, reduceCtorEq, ↓reduceIte]
      exact .initialized
    | lazy h =>
      change IsDisabled _ _ _ ⟨.lazy, if _ then .reservedIM else .disabled⟩
      rw [ite_eq_right (pseudo_not_im h)]
      exact .lazy .disabled

private theorem cousin_active_blocks {s t : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {rS wS rT wT : Sparse.Entries} {aliasesS aliasesT : Sparse.Tree}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (sTree : s.blocks loc.1 = some (rootItem root rS :: retagItem root via call wS :: aliasesS))
    (tTree : t.blocks loc.1 = some (rootItem root rT :: retagItem root via call wT :: aliasesT))
    (rSrc : rS loc.2 = some ⟨.initialized, .active⟩) (wSrc : wS loc.2 = some ⟨.initialized, .reserved false⟩)
    (rTgt : rT loc.2 = some ⟨.initialized, .active⟩) (wTgt : wT loc.2 = some ⟨.initialized, .reserved false⟩)
    (tagsS : ((rootItem root rS :: retagItem root via call wS :: aliasesS).map
      (fun i : Sparse.Item => i.info.tag)).Nodup)
    (tagsT : ((rootItem root rT :: retagItem root via call wT :: aliasesT).map
      (fun i : Sparse.Item => i.info.tag)).Nodup)
    (cousinsS : ∀ i ∈ aliasesS, accessRelation i.info.path [root, via] = .cousin)
    (cousinsT : ∀ i ∈ aliasesT, accessRelation i.info.path [root, via] = .cousin) :
    BlocksEqual s.calls (activatedCousinState s loc root via 10).blocks
      (activatedCousinState t loc root via 0).blocks := by
  let update := activateCousinItem root via loc.2
  have pointwise {re we : Sparse.Entries} {tail : Sparse.Tree}
      (r : re loc.2 = some ⟨.initialized, .active⟩)
      (tags : ((rootItem root re :: retagItem root via call we :: tail).map
        (fun i : Sparse.Item => i.info.tag)).Nodup)
      (cousins : ∀ i ∈ tail, accessRelation i.info.path [root, via] = .cousin)
      {i : Sparse.Item} (mem : i ∈ rootItem root re :: retagItem root via call we :: tail) :
      (update i).effective loc.2 =
        if i.info.path = [root] ∨ i.info.path = [root, via] then ⟨.initialized, .active⟩
        else cousinResult (i.effective loc.2) := by
    have ⟨diff, neq⟩ := cousin_tags tags
    rcases split_items mem with head | rest
    · rw [show (update i).effective loc.2 = _ from cousin_head_value diff r head]
      rcases List.mem_cons.mp head with rfl | last
      · simp [Sparse.ItemInfo.path, rootInfo]
      · obtain rfl := List.mem_singleton.mp last
        simp [Sparse.ItemInfo.path, retagInfo]
    · obtain ⟨noRoot, noWriter⟩ := not_head (cousins i rest)
      rw [show (update i).effective loc.2 = _ from cousin_update_at (neq i rest).1 (neq i rest).2]
      simp [noRoot, noWriter]
  intro block
  by_cases here : block = loc.1
  · subst block
    rw [cousin_changed_block sTree, cousin_changed_block tTree]
    have prior := related loc.1
    rw [sTree, tTree] at prior
    intro off
    by_cases onByte : off = loc.2
    · subst off
      have old := prior loc.2
      refine ⟨?_, ?_⟩
      · simpa only [List.map_map, Function.comp_def, Sparse.Item.project, cousin_update_info] using old.metadata
      · intro a ma b mb tagEq
        simp only [List.map_map, Function.comp_def] at ma mb
        obtain ⟨i, mi, rfl⟩ := List.mem_map.mp ma
        obtain ⟨j, mj, rfl⟩ := List.mem_map.mp mb
        change (update i).info.path = (update j).info.path at tagEq
        simp only [update, cousin_update_info] at tagEq
        have rel := old.permissions (i.project loc.2) (List.mem_map_of_mem mi)
          (j.project loc.2) (List.mem_map_of_mem mj) tagEq
        refine ⟨by simpa only [Sparse.Item.project, update, cousin_update_info] using rel.1, ?_⟩
        change PermEqUpTo _ _ _ (update i).info.path (update i).info.protector _
          ((update i).effective loc.2) ((update j).effective loc.2)
        rw [show (update i).info = i.info from cousin_update_info root via loc.2 i]
        obtain alike | ⟨witness, dl, dr⟩ := im_same_or_disabled rel.2
        · have sameInit : (i.effective loc.2).init = (j.effective loc.2).init := init_of_related rel.2
          change (i.effective loc.2).permission = .reservedIM ↔
            (j.effective loc.2).permission = .reservedIM at alike
          have eq : (update i).effective loc.2 = (update j).effective loc.2 := by
            rw [pointwise rSrc tagsS cousinsS mi, pointwise rTgt tagsT cousinsT mj, tagEq]
            simp [cousinResult, sameInit, alike]
          rw [eq]
          exact .refl _
        · have ds := disabled_after_cousins (cousin_tags tagsS).2 rSrc wSrc dl
          have dt := disabled_after_cousins (cousin_tags tagsT).2 rTgt wTgt dr
          exact .disabledParent witness ds dt
            ((cousin_keeps_init (cousin_tags tagsS).1 (cousin_tags tagsS).2 wSrc mi loc.2).trans
              ((init_of_related rel.2).trans
                (cousin_keeps_init (cousin_tags tagsT).1 (cousin_tags tagsT).2 wTgt mj loc.2).symm))
    · have project (items : Sparse.Tree) :
          (items.map update).map (Sparse.Item.project off) = items.map (Sparse.Item.project off) := by
        simp only [List.map_map, Function.comp_def, Sparse.Item.project, update, cousin_update_info,
          cousin_update_other root via _ onByte]
        rfl
      rw [project, project]
      exact prior off
  · rw [cousin_other_block s loc root via 10 here, cousin_other_block t loc root via 0 here]
    exact related block


private theorem cousin_frame {t s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {loc : Location} {cell : Sparse.Place} {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries} {aliases : Sparse.Tree}
    (old : OpenCall.Frame view owners call [root, via] cell.location loc (.reserved false) t s)
    (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (distinct : root ≠ via) (neq : ∀ i ∈ aliases, i.info.tag ≠ root ∧ i.info.tag ≠ via)
    (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (separate : cell.location.1 ≠ loc.1) :
    OpenCall.Frame (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10) := by
  have different : cell.location ≠ loc := fun h => separate (congrArg Prod.fst h)
  refine ⟨old.token, old.localCell,
    by simpa [activatedCousinState, OpenCall.overwrite, different] using old.targetPointer,
    by simpa [activatedCousinState, OpenCall.overwrite, different] using old.sourcePointer,
    fun _ => Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨_, activateCousinItem root via loc.2 (retagItem root via call we), cousin_changed_block tree,
      List.mem_map_of_mem (by simp), ?_, ?_, ?_⟩
    · rw [cousin_update_info]
      rfl
    · rw [cousin_update_info]
      rfl
    · rw [cousin_update_writer distinct, writer_active]
  · intro block out found item mem off protects initialized
    rcases cousin_other_tree tree found with ⟨rfl, rfl⟩ | ⟨_, before⟩
    · obtain ⟨origin, member, rfl⟩ := List.mem_map.mp mem
      rw [cousin_update_info] at protects ⊢
      rw [cousin_keeps_init distinct neq w member off] at initialized
      exact old.footprint _ _ tree origin member off protects initialized
    · exact old.footprint block out before item mem off protects initialized

private theorem cousin_owned {s : Sparse.State} {view : HeapletView} {owners : CallMap}
    {loc : Location} {root via : Sparse.NumericTag} {call : CallId}
    {re we : Sparse.Entries} {aliases : Sparse.Tree}
    (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (cousins : ∀ i ∈ aliases, accessRelation i.info.path [root, via] = .cousin)
    (neq : ∀ i ∈ aliases, i.info.tag ≠ root ∧ i.info.tag ≠ via)
    (token : owners call = some [([root, via], loc)]) :
    ProtectedScalar (activeView view [root, via] loc) owners (activatedCousinState s loc root via 10) call [root, via] loc := by
  refine ⟨by simp [activatedCousinState, OpenCall.overwrite], Or.inl ⟨rfl, rfl⟩, token, ?_, ?_⟩
  · intro out found item mem child
    rw [cousin_changed_block tree] at found
    cases found
    obtain ⟨origin, member, rfl⟩ := List.mem_map.mp mem
    rw [cousin_update_info] at child
    rcases split_items member with head | tail
    · rcases List.mem_cons.mp head with rfl | last
      · simp [rootInfo, Sparse.ItemInfo.path, root_rel] at child
      · obtain rfl := List.mem_singleton.mp last
        simp [retagInfo, Sparse.ItemInfo.path, accessRelation] at child
    · rw [cousins origin tail] at child
      cases child
  · intro out found item mem cousin
    rw [cousin_changed_block tree] at found
    cases found
    obtain ⟨origin, member, rfl⟩ := List.mem_map.mp mem
    rw [cousin_update_info] at cousin
    rcases split_items member with head | tail
    · exact (pair_paths head (List.mem_cons_of_mem _ List.mem_cons_self) cousin).elim
    · rw [cousin_update_at (neq _ tail).1 (neq _ tail).2]
      exact Or.inr (cousin_perm_valid _)


private theorem no_blocker_transport {s t : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {rS wS : Sparse.Entries} {aliasesS right : Sparse.Tree}
    (related : BlocksEqual s.calls s.blocks t.blocks) (calls : s.calls = t.calls)
    (sTree : s.blocks loc.1 = some (rootItem root rS :: retagItem root via call wS :: aliasesS))
    (tTree : t.blocks loc.1 = some right)
    (clearS : ∀ i ∈ aliasesS, (i.effective loc.2).init = .lazy ∨
      protectorActive s.calls i.info.protector = false)
    {j : Sparse.Item} (mem : j ∈ right) (cousin : accessRelation j.info.path [root, via] = .cousin) :
    (j.effective loc.2).init = .lazy ∨ protectorActive t.calls j.info.protector = false := by
  obtain ⟨i, hi, path, prot, init⟩ := related_item related sTree tTree mem
  rw [← path] at cousin
  rcases split_items hi with head | tail
  · exact (pair_paths head (List.mem_cons_of_mem _ List.mem_cons_self) cousin).elim
  · rw [← init, ← prot, ← calls]
    exact clearS i tail

private theorem cousin_state_eq {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {v : Int} {items : Sparse.Tree} (tree : s.blocks loc.1 = some items) :
    { OpenCall.overwrite s loc (.integer v) with
      blocks := replaceBlock s.blocks loc.1 (items.map (activateCousinItem root via loc.2)) } =
      activatedCousinState s loc root via v := by
  have blocks : replaceBlock s.blocks loc.1 (items.map (activateCousinItem root via loc.2)) =
      (activatedCousinState s loc root via v).blocks := by
    funext b
    by_cases h : b = loc.1
    · subst b
      rw [cousin_changed_block tree]
      simp [replaceBlock]
    · rw [cousin_other_block s loc root via v h]
      simp [replaceBlock, h]
  rw [blocks]
  rfl

private theorem paired_cousin_writes {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (restT restS : Source.Expr)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t)
    (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (targetTree : CousinAllocation t loc root via call) (sourceTree : CousinAllocation s loc root via call)
    (allocated : (s.heap loc).isSome = true)
    (sourceAccess : ∃ old new, s.blocks loc.1 = some old ∧
      ProtectedWrite.write old s.calls ⟨loc, via, 1⟩ = some new) :
    TraceStep programT cell loc t (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 0])) restT)
      (.inl (seq (.val [.poison]) restT)) (activatedCousinState t loc root via 0) ∧
    TraceStep programS cell loc s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10])) restS)
      (.inl (seq (.val [.poison]) restS)) (activatedCousinState s loc root via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10) ∧
    Source.StateWF (activatedCousinState t loc root via 0) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedCousinState s loc root via 10) call [root, via] loc ∧
    LocalCleanup (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10)
      loc cell.location cell.tag ∧
    (activatedCousinState t loc root via 0).heap loc = some (.integer 0) := by
  obtain ⟨reS, weS, as, st, cousinsS⟩ := sourceTree
  obtain ⟨_, _, oldT, tt, cousinsT⟩ := targetTree
  obtain ⟨old, new, lookup, access⟩ := sourceAccess
  rw [st] at lookup
  cases lookup
  have tagsS := lookup_nodup framed.wf st
  have tagsT := lookup_nodup wfT tt
  obtain ⟨ne, neqS⟩ := cousin_tags tagsS
  have clearS (i : Sparse.Item) (member : i ∈ as) :
      (i.effective loc.2).init = .lazy ∨ protectorActive s.calls i.info.protector = false := by
    apply write_excludes_blocker access
      (cousin_writer_found (call := call) (re := reS) (we := weS) (tail := as) ne)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
    change (accessRelation i.info.path [root, via]).isLocal = false
    simp [cousinsS i member, Relation.isLocal]
  have clearT (i : Sparse.Item) (member : i ∈ oldT) :
      (i.effective loc.2).init = .lazy ∨ protectorActive t.calls i.info.protector = false :=
    no_blocker_transport framed.related.blocks framed.related.calls st tt clearS (by simp [member]) (cousinsT i member)
  obtain ⟨rS, wS, rT, wT⟩ := reserved_entries framed wfT allocated st tt cousinsS clearS
  have tAllocated := (framed.related.heapDomain loc).symm.trans allocated
  have accessT := cousin_write wfT tt rT wT cousinsT clearT
  have accessS := cousin_write framed.wf st rS wS cousinsS clearS
  have tailT := trace_write_of_access (program := programT) (cell := cell) (v := 0)
    (rest := restT) tt accessT tAllocated
  have tailS := trace_write_of_access (program := programS) (cell := cell) (v := 10)
    (rest := restS) st access allocated
  rw [Option.some.inj (access.symm.trans accessS)] at tailS
  rw [cousin_state_eq tt] at tailT
  rw [cousin_state_eq st] at tailS
  have relation := activation_related_with_blocks framed.related allocated framed.frame.token
    (cousin_active_blocks framed.related.blocks st tt rS wS rT wT tagsS tagsT cousinsS cousinsT)
  have frame := cousin_frame framed.frame st ne neqS wS cleanup.separate
  have owned := cousin_owned (view := view) st cousinsS neqS framed.frame.token
  have cleaned := cleanup_transport (t' := activatedCousinState t loc root via 0)
    (s' := activatedCousinState s loc root via 10) cleanup (overwrite_domain t loc 0 tAllocated)
    (overwrite_domain s loc 10 allocated) (cousin_other_block t loc root via 0 cleanup.separate)
    (cousin_other_block s loc root via 10 cleanup.separate)
  exact ⟨tailT, tailS, ⟨relation, cousin_wf framed.wf allocated st rS wS clearS, frame⟩,
    cousin_wf wfT tAllocated tt rT wT clearT, owned, cleaned, by simp [activatedCousinState, OpenCall.overwrite]⟩

theorem cousin_store_of_step {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s s' : Sparse.State} {nextS : Thread} (restT restS : Source.Expr)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t)
    (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (targetTree : CousinAllocation t loc root via call) (sourceTree : CousinAllocation s loc root via call)
    (stepS : Step programS s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10])) restS) nextS s') :
    let t' := activatedCousinState t loc root via 0
    let expectedS := activatedCousinState s loc root via 10
    nextS = .inl (seq (.val [.poison]) restS) ∧ s' = expectedS ∧
    Step programT t (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 0])) restT)
      (.inl (seq (.val [.poison]) restT)) t' ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10) ∧
    Source.StateWF (activatedCousinState t loc root via 0) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedCousinState s loc root via 10) call [root, via] loc ∧
    LocalCleanup (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10)
      loc cell.location cell.tag ∧
    (activatedCousinState t loc root via 0).heap loc = some (.integer 0) := by
  obtain ⟨_, allocated, old, new, lookup, access, _⟩ := literal_store_step_iff.mp stepS
  obtain ⟨target, source, facts⟩ := paired_cousin_writes (programT := programT) (programS := programS)
    restT restS framed wfT cleanup targetTree sourceTree allocated ⟨old, new, lookup, access⟩
  have ⟨thread, state⟩ := literal_store_deterministic stepS (trace_step source)
  exact ⟨thread, state, trace_step target, facts⟩

theorem cousin_load_steps {programT programS : Program} {scalarRel : ScalarRel} {view : HeapletView}
    {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (restT restS : Source.Expr)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (size : cell.size = 1) (cleanup : LocalCleanup t s loc cell.location cell.tag) :
    let pointer : Source.Expr := .val [.pointer loc via]
    let afterCopyT := seq (.write (.deref pointer 1) (.val [.integer 0])) restT
    let afterCopyS := seq (.write (.deref pointer 1) (.val [.integer 10])) restS
    Step programT t (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer 0])) restT) (.inl afterCopyT) t ∧
    Step programS s (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer 10])) restS) (.inl afterCopyS) s ∧
    Step programT t afterCopyT (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 0])) restT)) t ∧
    Step programS s afterCopyS (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10])) restS)) s := by
  obtain ⟨readT, readS⟩ := local_reads framed.related framed.wf size cleanup
  obtain ⟨tCopy, tDeref⟩ := framed_load_steps (v := 0) (rest := restT) (program := programT)
    size framed.frame.targetPointer readT
  obtain ⟨sCopy, sDeref⟩ := framed_load_steps (v := 10) (rest := restS) (program := programS)
    size framed.frame.sourcePointer readS
  exact ⟨trace_step tCopy, trace_step sCopy, trace_step tDeref, trace_step sDeref⟩

private theorem paired_cousin_activation {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t)
    (size : cell.size = 1) (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (targetTree : CousinAllocation t loc root via call) (sourceTree : CousinAllocation s loc root via call)
    (allocated : (s.heap loc).isSome = true)
    (sourceAccess : ∃ old new, s.blocks loc.1 = some old ∧
      ProtectedWrite.write old s.calls ⟨loc, via, 1⟩ = some new) :
    Concurrent.LocalSteps (TraceStep programT cell loc) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedCousinState t loc root via 0) ∧
    Concurrent.LocalSteps (TraceStep programS cell loc) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedCousinState s loc root via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10) ∧
    Source.StateWF (activatedCousinState t loc root via 0) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedCousinState s loc root via 10) call [root, via] loc ∧
    LocalCleanup (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10)
      loc cell.location cell.tag ∧
    (activatedCousinState t loc root via 0).heap loc = some (.integer 0) := by
  obtain ⟨writeT, writeS, facts⟩ := paired_cousin_writes (programT := programT) (programS := programS)
    (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))
    (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))
    framed wfT cleanup targetTree sourceTree allocated sourceAccess
  obtain ⟨readT, readS⟩ := local_reads framed.related framed.wf size cleanup
  exact ⟨framed_load size framed.frame.targetPointer readT (.cons writeT (.cons trace_discard_write .refl)),
    framed_load size framed.frame.sourcePointer readS (.cons writeS (.cons trace_discard_write .refl)), facts⟩

private theorem prefix_safe {program : Program} {initial current : Pool} {history : List Nat}
    (safe : Concurrent.PoolSafe (Step program) initial)
    (reached : Concurrent.PoolSteps (Step program) initial history current) :
    Concurrent.PoolSafe (Step program) current := by
  intro schedule final run i e lookup
  have append : Concurrent.PoolSteps (Step program) initial (history ++ schedule) final := by
    clear safe
    induction reached with
    | refl => exact run
    | cons step _ ih => exact .cons step (ih run)
  exact safe append lookup

theorem activate_after_f_of_safe {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t : Sparse.State} {initial source : Pool} {history : List Nat} {i : Nat}
    (argGT argGS : Source.Result)
    (atAfterF : source.threads[i]? = some (asThread (OpenCall.afterF cell call argGS false)))
    (safe : Concurrent.PoolSafe (Step programS) initial)
    (reached : Concurrent.PoolSteps (Step programS) initial history source)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc
      (.reserved false) t source.state)
    (wfT : Source.StateWF t)
    (size : cell.size = 1) (cleanup : LocalCleanup t source.state loc cell.location cell.tag)
    (targetTree : CousinAllocation t loc root via call) (sourceTree : CousinAllocation source.state loc root via call) :
    let t' := activatedCousinState t loc root via 0
    let s' := activatedCousinState source.state loc root via 10
    let atGT := .inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))
    let atGS := .inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))
    Concurrent.LocalSteps (Step programT) 4 (asThread (OpenCall.afterF cell call argGT true)) t atGT t' ∧
    Concurrent.PoolSteps (Step programS) source [i, i, i, i] (source.replace i atGS s') ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active t' s' ∧
    Source.StateWF t' ∧ ProtectedScalar (activeView view [root, via] loc) owners s' call [root, via] loc ∧
    LocalCleanup t' s' loc cell.location cell.tag ∧ t'.heap loc = some (.integer 0) := by
  obtain ⟨_, allocated, old, new, tree, access, _⟩ := source_store_of_safe
    argGS atAfterF (prefix_safe safe reached) framed size cleanup
  obtain ⟨targetRun, sourceRun, rest⟩ := paired_cousin_activation (programT := programT)
    (programS := programS) argGT argGS framed wfT size cleanup targetTree sourceTree allocated
    ⟨old, new, tree, access⟩
  exact ⟨trace_steps targetRun, (trace_steps sourceRun).toPool atAfterF, rest⟩


private theorem cousin_state_of_disabled {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {aliases : Sparse.Tree} {v : Int}
    (wf : Source.StateWF s)
    (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (safe : ∀ i ∈ aliases, DisabledCousinAt s.calls [root, via] loc.2 i) :
    activatedCousinState s loc root via v = activatedState s loc via v := by
  obtain ⟨ne, tags⟩ := cousin_tags (lookup_nodup wf tree)
  have same : (rootItem root re :: retagItem root via call we :: aliases).map
      (activateCousinItem root via loc.2) =
      (rootItem root re :: retagItem root via call we :: aliases).map (activateItem via loc.2) := by
    apply List.map_congr_left
    intro i mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [cousin_update_root, root_stays ne]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact cousin_update_writer ne
    · obtain ⟨nr, nw⟩ := tags i mem
      obtain ⟨_, init, entry, _⟩ := safe i mem
      have result : cousinResult (i.effective loc.2) = ⟨init, .disabled⟩ := by
        simp [cousinResult, Sparse.Item.effective, entry]
      unfold activateCousinItem activateItem
      simp only [nr, nw, ↓reduceIte, result]
      congr 1
      funext k
      by_cases h : k = loc.2 <;> simp [h, entry]
  have blocks : (activatedCousinState s loc root via v).blocks = (activatedState s loc via v).blocks := by
    funext block
    by_cases here : block = loc.1
    · subst block
      rw [cousin_changed_block tree, changed_block rfl tree, same]
    · rw [cousin_other_block s loc root via v here, other_block s loc via v here]
  change { OpenCall.overwrite s loc (.integer v) with
    blocks := (activatedCousinState s loc root via v).blocks } = _
  rw [blocks]
  rfl

theorem activate_after_f_with_aliases {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t) (site : AliasedSite cell loc root via call t s) :
    Concurrent.LocalSteps (TraceStep programT cell loc) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedState t loc via 0) ∧
    Concurrent.LocalSteps (TraceStep programS cell loc) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedState s loc via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) ∧
    Source.StateWF (activatedState t loc via 0) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc ∧
    LocalCleanup (activatedState t loc via 0) (activatedState s loc via 10) loc cell.location cell.tag ∧
    (activatedState t loc via 0).heap loc = some (.integer 0) := by
  obtain ⟨_, _, _, st, safeS⟩ := site.sourceTree
  obtain ⟨_, _, _, tt, safeT⟩ := site.targetTree
  have shapeS : CousinAllocation s loc root via call := ⟨_, _, _, st, fun i h => (safeS i h).1⟩
  have shapeT : CousinAllocation t loc root via call := ⟨_, _, _, tt, fun i h => (safeT i h).1⟩
  have ⟨rS, wS, _, _⟩ := reserved_entries framed wfT site.allocated st tt
    (fun i mem => (safeS i mem).1) (fun i mem => by
      obtain ⟨_, init, entry, clear⟩ := safeS i mem
      simpa [Sparse.Item.effective, entry] using clear)
  have run := paired_cousin_activation (programT := programT) (programS := programS)
    argGT argGS framed wfT site.size site.cleanup shapeT shapeS site.allocated
    ⟨_, _, st, aliased_write framed.wf st rS wS safeS⟩
  rw [cousin_state_of_disabled wfT tt safeT, cousin_state_of_disabled framed.wf st safeS] at run
  exact run


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases
