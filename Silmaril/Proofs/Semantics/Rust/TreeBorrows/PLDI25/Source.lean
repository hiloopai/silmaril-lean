module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sequential.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source

open Silmaril.Semantics.Rust.TreeBorrows
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source

private theorem fill_snoc (frames : List Frame) (frame : Frame) (e : Expr) :
    fill (frames ++ [frame]) e = frame.fill (fill frames e) :=
  List.foldl_append

private theorem head_stuck {head : HeadRelation} (bounds : HeadBounds head)
    {e e' : Expr} {s next : PLDI25.Sparse.State} {spawned : List Expr}
    (step : head e s e' next spawned) : e.toResult = none := by
  rcases bounds.invert step with checked | remaining
  · cases checked <;> rfl
  · cases remaining <;> rfl

private theorem result_of_fill {frames : List Frame} {e : Expr} {r : Result}
    (result : (fill frames e).toResult = some r) : frames = [] ∧ e.toResult = some r := by
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, h⟩
  · exact ⟨rfl, result⟩
  · rw [h, List.concat_eq_append, fill_snoc] at result
    cases frame <;> cases result

theorem prim_step_stuck_result {head : HeadRelation} (bounds : HeadBounds head)
    {e e' : Expr} {s next : PLDI25.Sparse.State} {spawned : List Expr}
    (step : PrimStep head e s e' next spawned) : e.toResult = none := by
  obtain ⟨frames, redex, reduct, rfl, rfl, base⟩ := step
  cases h : (fill frames redex).toResult with
  | none => rfl
  | some r =>
    have ⟨_, impossible⟩ := result_of_fill h
    rw [head_stuck bounds base] at impossible
    cases impossible

theorem prim_step_fill {head : HeadRelation} (frame : Frame)
    {e e' : Expr} {s next : PLDI25.Sparse.State} {spawned : List Expr}
    (step : PrimStep head e s e' next spawned) :
    PrimStep head (frame.fill e) s (frame.fill e') next spawned := by
  obtain ⟨frames, redex, reduct, rfl, rfl, base⟩ := step
  exact ⟨frames ++ [frame], redex, reduct, (fill_snoc _ _ _).symm, (fill_snoc _ _ _).symm, base⟩

theorem read_mem_locations (heap : PLDI25.Sparse.Heap) (p : PLDI25.Sparse.Place) :
    readMem heap p.location.1 p.location.2 p.size = p.locations.mapM heap := by
  obtain ⟨⟨block, off⟩, tag, size⟩ := p
  induction size generalizing off with
  | zero => rfl
  | succ size ih =>
    have locs : (⟨(block, off), tag, size + 1⟩ : PLDI25.Sparse.Place).locations =
        (block, off) :: (⟨(block, off + 1), tag, size⟩ : PLDI25.Sparse.Place).locations := by
      unfold PLDI25.Sparse.Place.locations PLDI25.Sparse.Place.offsets
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
        Int.natCast_zero, Int.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      congr 1
      omega
    change readMem heap block off (size + 1) =
      (⟨(block, off), tag, size + 1⟩ : PLDI25.Sparse.Place).locations.mapM heap
    rw [locs, List.mapM_cons, readMem, ih]
    cases heap (block, off) <;>
      cases (⟨(block, off + 1), tag, size⟩ : PLDI25.Sparse.Place).locations.mapM heap <;> rfl

theorem prim_step_copy_iff {head : HeadRelation} (bounds : HeadBounds head)
    (p : PLDI25.Sparse.Place) (s next : PLDI25.Sparse.State) (e' : Expr) (spawned : List Expr) :
    PrimStep head (.copy (.place p)) s e' next spawned ↔
      ∃ v, s.copy p = some (v, next) ∧ e' = .val v ∧ spawned = [] := by
  constructor
  · rintro ⟨frames, redex, reduct, source, rfl, base⟩
    rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, h⟩
    · change PLDI25.Expr.copy (.place p) = redex at source
      subst redex
      rcases bounds.invert base with checked | remaining
      · cases checked with
        | copyPositive positive heap access =>
          rw [read_mem_locations] at heap
          exact ⟨_, (PLDI25.Sparse.State.copy_positive_iff _ _ _ _ positive).mpr
            ⟨heap, _, access, rfl⟩, rfl, rfl⟩
        | copyZero zero heap =>
          simp [readMem, zero] at heap
          subst_vars
          exact ⟨[], PLDI25.Sparse.State.copy_zero _ p zero, rfl, rfl⟩
      · cases remaining
    · rw [h, List.concat_eq_append, fill_snoc] at source
      cases frame <;> simp only [Frame.fill, reduceCtorEq, PLDI25.Expr.copy.injEq] at source
      have result : (fill inner redex).toResult = some (.place p) := by rw [← source]; rfl
      have ⟨_, impossible⟩ := result_of_fill result
      rw [head_stuck bounds base] at impossible
      cases impossible
  · rintro ⟨v, copy, rfl, rfl⟩
    have heap : readMem s.heap p.location.1 p.location.2 p.size = some v := by
      rw [read_mem_locations]
      exact s.copy_value next p v copy
    refine ⟨[], _, _, rfl, rfl, bounds.includes ?_⟩
    by_cases zero : p.size = 0
    · rw [s.copy_zero p zero] at copy
      cases copy
      exact .copyZero zero heap
    · obtain ⟨_, blocks, access, rfl⟩ := (s.copy_positive_iff next p v zero).mp copy
      exact .copyPositive zero heap access

theorem prim_step_let_iff {head : HeadRelation} (bounds : HeadBounds head)
    (x : Option String) (rhs body e' : Expr) (s next : PLDI25.Sparse.State) (spawned : List Expr) :
    PrimStep head (.letE x rhs body) s e' next spawned ↔
      (∃ r, rhs.toResult = some r ∧ e' = body.bindResult x r ∧ next = s ∧ spawned = []) ∨
      (∃ rhs', rhs.toResult = none ∧ PrimStep head rhs s rhs' next spawned ∧
        e' = .letE x rhs' body) := by
  constructor
  · rintro ⟨frames, redex, reduct, source, rfl, base⟩
    rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, h⟩
    · change PLDI25.Expr.letE x rhs body = redex at source
      subst redex
      rcases bounds.invert base with checked | remaining
      · cases checked with
        | bind result => exact Or.inl ⟨_, result, rfl, rfl, rfl⟩
      · cases remaining
    · rw [h, List.concat_eq_append, fill_snoc] at source
      cases frame <;> simp only [Frame.fill, reduceCtorEq, PLDI25.Expr.letE.injEq] at source
      obtain ⟨rfl, rhsEq, rfl⟩ := source
      have step : PrimStep head rhs s (fill inner reduct) next spawned :=
        ⟨inner, redex, reduct, rhsEq, rfl, base⟩
      exact Or.inr ⟨_, prim_step_stuck_result bounds step, step, by
        rw [h, List.concat_eq_append, fill_snoc]; rfl⟩
  · rintro (⟨r, result, rfl, rfl, rfl⟩ | ⟨rhs', _, step, rfl⟩)
    · exact ⟨[], _, _, rfl, rfl, bounds.includes (.bind result)⟩
    · exact prim_step_fill (.letRhs x body) step

private theorem let_copy_iff {head : HeadRelation} (bounds : HeadBounds head)
    (x : Option String) (p : PLDI25.Sparse.Place) (body e' : Expr) (s next : PLDI25.Sparse.State) :
    PrimStep head (.letE x (.copy (.place p)) body) s e' next [] ↔
      ∃ v, s.copy p = some (v, next) ∧ e' = .letE x (.val v) body := by
  simp only [prim_step_let_iff bounds, PLDI25.Expr.toResult, reduceCtorEq, false_and,
    exists_false, false_or, true_and, prim_step_copy_iff bounds, and_true]
  constructor
  · rintro ⟨_, ⟨v, copy, rfl⟩, rfl⟩
    exact ⟨v, copy, rfl⟩
  · rintro ⟨v, copy, rfl⟩
    exact ⟨_, ⟨v, copy, rfl⟩, rfl⟩

private theorem let_value_iff {head : HeadRelation} (bounds : HeadBounds head)
    (x : String) (v : PLDI25.Sparse.Value) (body e' : Expr) (s next : PLDI25.Sparse.State) :
    PrimStep head (.letE (some x) (.val v) body) s e' next [] ↔
      e' = body.subst x (.val v) ∧ next = s := by
  simp [prim_step_let_iff bounds, PLDI25.Expr.toResult, PLDI25.Expr.bindResult,
    eq_comm (a := PLDI25.Result.val v)]

private theorem bind_first (x y : String) (b : PLDI25.Sparse.Place) (body : Expr)
    (v : PLDI25.Sparse.Value) (distinct : x ≠ y) :
    (PLDI25.Expr.letE (some y) (.copy (.place b)) body).subst x (.val v) =
      .letE (some y) (.copy (.place b)) (body.subst x (.val v)) := by
  simp [PLDI25.Expr.subst, distinct.symm]

theorem four_steps_iff {head : HeadRelation} (bounds : HeadBounds head)
    (x y : String) (a b : PLDI25.Sparse.Place) (body last : Expr) (s final : PLDI25.Sparse.State)
    (distinct : x ≠ y) :
    Steps head 4 (adjacentReads x y a b body) s last final ↔
      ∃ va mid vb, s.copy a = some (va, mid) ∧ mid.copy b = some (vb, final) ∧
        (body.subst x (.val va)).subst y (.val vb) = last := by
  constructor
  · rintro ⟨e1, s1, step1, e2, s2, step2, e3, s3, step3, e4, s4, step4, rfl, rfl⟩
    obtain ⟨va, copyA, rfl⟩ := (let_copy_iff bounds _ _ _ _ _ _).mp step1
    obtain ⟨rfl, rfl⟩ := (let_value_iff bounds _ _ _ _ _ _).mp step2
    rw [bind_first _ _ _ _ _ distinct] at step3
    obtain ⟨vb, copyB, rfl⟩ := (let_copy_iff bounds _ _ _ _ _ _).mp step3
    obtain ⟨rfl, rfl⟩ := (let_value_iff bounds _ _ _ _ _ _).mp step4
    exact ⟨va, _, vb, copyA, copyB, rfl⟩
  · rintro ⟨va, mid, vb, copyA, copyB, rfl⟩
    refine ⟨_, mid, (let_copy_iff bounds _ _ _ _ _ _).mpr ⟨va, copyA, rfl⟩, ?_⟩
    refine ⟨_, mid, (let_value_iff bounds _ _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [bind_first _ _ _ _ _ distinct]
    refine ⟨_, final, (let_copy_iff bounds _ _ _ _ _ _).mpr ⟨vb, copyB, rfl⟩, ?_⟩
    exact ⟨_, final, (let_value_iff bounds _ _ _ _ _ _).mpr ⟨rfl, rfl⟩, rfl, rfl⟩

theorem no_termination_before_four {head : HeadRelation} (bounds : HeadBounds head)
    (x y : String) (a b : PLDI25.Sparse.Place) (body : Expr) (s : PLDI25.Sparse.State) (distinct : x ≠ y) :
    NoTerminationWithin head (adjacentReads x y a b body) s 4 := by
  refine .succ rfl fun _ _ step1 => ?_
  obtain ⟨va, _, rfl⟩ := (let_copy_iff bounds _ _ _ _ _ _).mp step1
  refine .succ rfl fun _ _ step2 => ?_
  obtain ⟨rfl, rfl⟩ := (let_value_iff bounds _ _ _ _ _ _).mp step2
  rw [bind_first _ _ _ _ _ distinct]
  refine .succ rfl fun _ _ step3 => ?_
  obtain ⟨_, _, rfl⟩ := (let_copy_iff bounds _ _ _ _ _ _).mp step3
  exact .succ rfl fun _ _ _ => .zero

theorem steps_swap {head : HeadRelation} (bounds : HeadBounds head)
    (x y : String) (a b : PLDI25.Sparse.Place) (body last : Expr) (s final : PLDI25.Sparse.State)
    (distinct : x ≠ y) :
    Steps head 4 (adjacentReads x y a b body) s last final →
      Steps head 4 (adjacentReads y x b a body) s last final := by
  rw [four_steps_iff bounds _ _ _ _ _ _ _ _ distinct,
    four_steps_iff bounds _ _ _ _ _ _ _ _ distinct.symm]
  rintro ⟨va, mid, vb, copyA, copyB, lastEq⟩
  obtain ⟨rev, copyB', copyA'⟩ := s.copy_pair_swap mid final a b va vb copyA copyB
  exact ⟨vb, rev, va, copyB', copyA', (body.subst_commutes x y _ _ distinct).symm.trans lastEq⟩

theorem read_reorder_four {head : HeadRelation} (bounds : HeadBounds head)
    (x y : String) (a b : PLDI25.Sparse.Place) (body : Expr) (distinct : x ≠ y) :
    EventuallyEqualAt head (adjacentReads x y a b body) (adjacentReads y x b a body) 4 := by
  intro s _
  exact ⟨no_termination_before_four bounds x y a b body s distinct,
    no_termination_before_four bounds y x b a body s distinct.symm, fun last final =>
      ⟨steps_swap bounds x y a b body last s final distinct,
        steps_swap bounds y x b a body last s final distinct.symm⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source
