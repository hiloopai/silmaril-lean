module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Range.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25

private theorem mapM_failure_iff {α : Type} (wf : α → Prop) (a b : α → Option α)
    (stable : ∀ x y, wf x → a x = some y → (b y = none ↔ b x = none))
    (xs ys : List α) (valid : ∀ x ∈ xs, wf x) (first : xs.mapM a = some ys) :
    ys.mapM b = none ↔ xs.mapM b = none := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases head : a x with
    | none => simp [List.mapM_cons, head] at first
    | some y =>
      cases tail : xs.mapM a with
      | none => simp [List.mapM_cons, head, tail] at first
      | some rest =>
        simp [List.mapM_cons, head, tail] at first
        subst ys
        have headStable := stable x y (valid x (by simp)) head
        have tailStable := ih rest (fun x hx => valid x (List.mem_cons_of_mem _ hx)) tail
        cases by' : b y <;> cases bx : b x <;> simp_all [List.mapM_cons]
        cases left : rest.mapM b <;> cases right : xs.mapM b <;> simp_all

private theorem node_read_failure_iff (calls : List CallId) (a b : Tag) (x y : Node)
    (wf : x.perm.WellFormed) (step : x.applyAccess calls a .read = some y) :
    y.applyAccess calls b .read = none ↔ x.applyAccess calls b .read = none := by
  rcases x with ⟨tag, protector, old⟩
  unfold Node.applyAccess at step
  cases h : applyAccessPerm .read (accessRelation tag a) (protectorActive calls protector) old with
  | none => simp [h] at step
  | some next =>
    simp [h] at step
    subst y
    simpa [Node.applyAccess] using
      applyAccessPerm_read_failure_iff (accessRelation tag a) (accessRelation tag b)
        (protectorActive calls protector) old next wf h

private theorem tree_read_failure_iff (tree next : Tree) (calls : List CallId) (a b : Tag)
    (wf : tree.ReadWellFormed) (step : tree.applyAccess calls a .read = some next) :
    next.applyAccess calls b .read = none ↔ tree.applyAccess calls b .read = none := by
  have metadata := Tree.applyAccess_preserves_metadata tree next calls a .read step
  have tags : next.containsTag b = tree.containsTag b := by
    simpa only [List.any_map, Function.comp_def, Tree.containsTag] using
      congrArg (fun entries => entries.any fun entry => entry.1 == b) metadata
  unfold Tree.applyAccess at step ⊢
  rw [tags]
  split
  · split at step
    · exact mapM_failure_iff (fun n : Node => n.perm.WellFormed) _ _
        (node_read_failure_iff calls a b) tree next wf step
    · contradiction
  · rfl

/-- The unmodified cell is itself a successful result outside the range, even
when its block is absent. Inside the range the block and tag must both exist. -/
private def readCell (calls : List CallId) (place : Place) (loc : Location)
    (old : Option Tree) : Option (Option Tree) :=
  if loc ∈ place.locations then
    (old.bind fun tree => tree.applyAccess calls place.tag .read).map some
  else some old

private theorem read_eq_some_iff (forest next : Forest) (calls : List CallId) (place : Place) :
    forest.read calls place = some next ↔
      ∀ loc, readCell calls place loc (forest loc) = some (next loc) := by
  have covered loc (mem : loc ∈ place.locations) :
      readCell calls place loc (forest loc) = (forest.readAt calls place.tag loc).map some :=
    ite_eq_left mem
  unfold Forest.read
  split
  · rename_i allGood
    rw [List.all_eq_true] at allGood
    constructor
    · intro h loc
      injection h with h
      subst next
      by_cases mem : loc ∈ place.locations
      · specialize allGood loc mem
        obtain ⟨tree, atLoc⟩ := Option.isSome_iff_exists.mp allGood
        simp only [covered loc mem, ite_eq_left mem, atLoc, Option.map_some]
      · simp [readCell, mem]
    · intro h
      congr 1
      funext loc
      specialize h loc
      by_cases mem : loc ∈ place.locations
      · rw [covered loc mem, Option.map_eq_some_iff] at h
        obtain ⟨tree, atLoc, updated⟩ := h
        simpa only [ite_eq_left mem, atLoc] using updated
      · simpa [readCell, mem] using h
  · rename_i bad
    constructor
    · simp
    · intro h
      exfalso
      apply bad
      rw [List.all_eq_true]
      intro loc mem
      specialize h loc
      rw [covered loc mem, Option.map_eq_some_iff] at h
      obtain ⟨tree, atLoc, _⟩ := h
      simp [atLoc]

private theorem read_isSome_iff (forest : Forest) (calls : List CallId) (place : Place) :
    (forest.read calls place).isSome = true ↔
      ∀ loc, (readCell calls place loc (forest loc)).isSome = true := by
  constructor
  · rw [Option.isSome_iff_exists]
    rintro ⟨next, step⟩ loc
    simp [(read_eq_some_iff forest next calls place).mp step loc]
  · intro h
    rw [Option.isSome_iff_exists]
    refine ⟨fun loc => (readCell calls place loc (forest loc)).getD none, ?_⟩
    apply (read_eq_some_iff _ _ _ _).mpr
    intro loc
    specialize h loc
    cases atLoc : readCell calls place loc (forest loc) <;> simp_all

private theorem readCell_commutes (calls : List CallId) (a b : Place) (loc : Location)
    (old : Option Tree) :
    (readCell calls a loc old).bind (readCell calls b loc) =
      (readCell calls b loc old).bind (readCell calls a loc) := by
  have skip (p : Place) (outside : loc ∉ p.locations) : readCell calls p loc = some := by
    funext cell
    exact ite_eq_right outside
  by_cases ha : loc ∈ a.locations <;> by_cases hb : loc ∈ b.locations
  · cases old with
    | none => simp [readCell, ha, hb]
    | some tree =>
      simpa only [readCell, ite_eq_left ha, ite_eq_left hb, Option.bind_some, Option.bind_map,
        Option.map_bind, Function.comp_def] using
        congrArg (Option.map some) (Tree.read_commutes tree calls a.tag b.tag)
  · simp [skip b hb]
  · simp [skip a ha]
  · simp [skip a ha, skip b hb]

private theorem read_swap (forest first last : Forest) (calls : List CallId) (a b : Place)
    (readA : forest.read calls a = some first) (readB : first.read calls b = some last) :
    ((forest.read calls b).bind fun next => next.read calls a) = some last := by
  have atCell loc := (read_eq_some_iff _ _ _ _).mp readA loc
  have atNext loc := (read_eq_some_iff _ _ _ _).mp readB loc
  have swapped loc : (readCell calls b loc (forest loc)).bind (readCell calls a loc) =
      some (last loc) := by
    rw [← readCell_commutes calls a b loc, atCell loc]
    exact atNext loc
  cases rev : forest.read calls b with
  | none =>
    have good := (read_isSome_iff forest calls b).mpr (fun loc => by
      have h := swapped loc
      cases firstAt : readCell calls b loc (forest loc) with
      | none => simp [firstAt] at h
      | some _ => rfl)
    simp [rev] at good
  | some next =>
    simp only [Option.bind_some]
    apply (read_eq_some_iff _ _ _ _).mpr
    intro loc
    simpa [(read_eq_some_iff _ _ _ _).mp rev loc] using swapped loc

theorem forest_read_commutes (forest : Forest) (calls : List CallId) (a b : Place) :
    (forest.read calls a).bind (fun next => next.read calls b) =
      (forest.read calls b).bind (fun next => next.read calls a) := by
  apply Option.ext
  intro last
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨first, readA, readB⟩
    exact Option.bind_eq_some_iff.mp (read_swap forest first last calls a b readA readB)
  · rintro ⟨first, readB, readA⟩
    exact Option.bind_eq_some_iff.mp (read_swap forest first last calls b a readB readA)

private theorem readCell_failure_iff (calls : List CallId) (a b : Place) (loc : Location)
    (old next : Option Tree) (wf : ∀ tree, old = some tree → tree.ReadWellFormed)
    (readA : readCell calls a loc old = some next) :
    readCell calls b loc next = none ↔ readCell calls b loc old = none := by
  by_cases ha : loc ∈ a.locations <;> by_cases hb : loc ∈ b.locations
  · cases old with
    | none => simp [readCell, ha] at readA
    | some tree =>
      cases step : tree.applyAccess calls a.tag .read with
      | none => simp [readCell, ha, step] at readA
      | some updated =>
        simp [readCell, ha, step] at readA
        subst next
        simpa [readCell, hb] using
          tree_read_failure_iff tree updated calls a.tag b.tag (wf tree rfl) step
  · simp [readCell, hb]
  · simp [readCell, ha] at readA
    subst next
    rfl
  · simp [readCell, hb]

theorem forest_read_failure_iff (forest next : Forest) (calls : List CallId) (a b : Place)
    (wf : forest.ReadWellFormed) (readA : forest.read calls a = some next) :
    next.read calls b = none ↔ forest.read calls b = none := by
  have stable loc := readCell_failure_iff calls a b loc (forest loc) (next loc) (wf loc)
    ((read_eq_some_iff _ _ _ _).mp readA loc)
  apply Option.isSome_eq_isSome.mp
  apply Bool.eq_iff_iff.mpr
  rw [read_isSome_iff, read_isSome_iff]
  exact forall_congr' fun loc => Option.isSome_eq_isSome.mpr (stable loc) ▸ Iff.rfl

theorem copy_failure_iff (state : AddressedState) (a b : Place) (value : Value)
    (next : AddressedState) (wf : state.forest.ReadWellFormed) (readA : state.copy a = some (value, next)) :
    next.copy b = none ↔ state.copy b = none := by
  cases heapA : state.heap.read a with
  | none => simp [AddressedState.copy, heapA] at readA
  | some v =>
    cases treesA : state.forest.read state.calls a with
    | none => simp [AddressedState.copy, heapA, treesA] at readA
    | some forest =>
      simp [AddressedState.copy, heapA, treesA] at readA
      obtain ⟨rfl, rfl⟩ := readA
      cases heapB : state.heap.read b with
      | none => simp [AddressedState.copy, heapB]
      | some w =>
        have stable := forest_read_failure_iff state.forest forest state.calls a b wf treesA
        cases secondA : forest.read state.calls b <;>
          cases secondB : state.forest.read state.calls b <;>
          simp [AddressedState.copy, heapB, secondA, secondB] <;>
          simp [secondA, secondB] at stable

theorem copy_commutes (state : AddressedState) (a b : Place) :
    (do
      let (va, next) ← state.copy a
      let (vb, last) ← next.copy b
      pure (va, vb, last) : Option (Value × Value × AddressedState)) =
    (do
      let (vb, next) ← state.copy b
      let (va, last) ← next.copy a
      pure (va, vb, last)) := by
  cases heapA : state.heap.read a <;> cases heapB : state.heap.read b
  all_goals simp [AddressedState.copy, heapA, heapB, Option.bind_assoc]
  rename_i va vb
  have order := forest_read_commutes state.forest state.calls a b
  simpa only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def] using
    congrArg (Option.map fun forest => (va, vb, { state with forest })) order

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25
