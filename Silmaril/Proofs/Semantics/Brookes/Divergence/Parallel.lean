module

public import Silmaril.Semantics.Brookes.Divergence.Defs
public import Silmaril.Semantics.Brookes.Parallel.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Observation

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v w x y z r

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}
variable {left : Machine Store X A} {right : Machine Store Y B}

private theorem parallel_return {x : X} {y : Y} {a : A} {b : B} :
    (left.parallel right).inspect (x, y) = .inl (a, b) ↔
      left.inspect x = .inl a ∧ right.inspect y = .inl b := by
  cases h₁ : left.inspect x <;> cases h₂ : right.inspect y <;>
    simp [Machine.parallel, h₁, h₂, Prod.mk.injEq]

private theorem finishes_nonempty {C : Type r} {Z : Type z} {m : Machine Store Z C}
    {z : Z} {trace : Trace Store} {c : C}
    (path : m.Finishes z trace c) : trace ≠ [] := by
  cases path <;> simp

private theorem prepend_reduces (edge : Transition Store) {source target : Trace Store}
    (deduction : Reduces source target) : Reduces (edge :: source) (edge :: target) :=
  deduction.append_left [edge]

private theorem return_on_left {x : X} {y : Y} {a : A} {b : B} {word : Trace Store}
    (h : left.inspect x = .inl a) (path : right.Finishes y word b) :
    (left.parallel right).Finishes (x, y) word (a, b) := by
  induction path with
  | done hr s => exact .done (parallel_return.mpr ⟨h, hr⟩) s
  | @step _ next _ _ _ _ _ hs hr _ ih =>
    exact .step (next := (x, next)) (parallel_steps_iff.mpr (.inr ⟨hs, rfl⟩)) hr ih

private theorem return_on_right {x : X} {y : Y} {a : A} {b : B} {word : Trace Store}
    (path : left.Finishes x word a) (h : right.inspect y = .inl b) :
    (left.parallel right).Finishes (x, y) word (a, b) := by
  induction path with
  | done hl s => exact .done (parallel_return.mpr ⟨hl, h⟩) s
  | @step _ next _ _ _ _ _ hs hr _ ih =>
    exact .step (next := (next, y)) (parallel_steps_iff.mpr (.inl ⟨hs, rfl⟩)) hr ih

private theorem finishes_to_shuffle {pair : X × Y} {result : A × B} {word : Trace Store}
    (path : (left.parallel right).Finishes pair word result) :
    ∃ l r merged, left.Finishes pair.1 l result.1 ∧ right.Finishes pair.2 r result.2 ∧
      Shuffle l r merged ∧ Reduces merged word := by
  induction path with
  | @done pair result h s =>
    obtain ⟨hl, hr⟩ := parallel_return.mp h
    exact ⟨_, _, _, .done hl s, .done hr s, .left _ (.right _ .nil),
      .tail (.refl _) (Rewrite.mumble [] [] s s s)⟩
  | @step pair next label s t _ _ hs hr _ ih =>
    obtain ⟨l, r, merged, hl, hr', shuffle, deduction⟩ := ih
    rcases parallel_steps_iff.mp hs with ⟨step, parked⟩ | ⟨step, parked⟩
    · exact ⟨_, r, _, .step step hr hl, parked ▸ hr', .left _ shuffle,
        prepend_reduces (s, t) deduction⟩
    · exact ⟨l, _, _, parked ▸ hl, .step step hr hr', .right _ shuffle,
        prepend_reduces (s, t) deduction⟩

private theorem shuffle_nil_left {l word : Trace Store} (h : Shuffle [] l word) : l = word := by
  cases h with
  | nil => rfl
  | right _ h => exact congrArg (List.cons _) (shuffle_nil_left h)

private theorem shuffle_to_finishes {x : X} {y : Y} {a : A} {b : B} {l r word : Trace Store}
    (shuffle : Shuffle l r word) (hl : left.Finishes x l a) (hr : right.Finishes y r b) :
    ∃ raw, (left.parallel right).Finishes (x, y) raw (a, b) ∧ Reduces raw word := by
  induction shuffle generalizing x y with
  | nil => exact (finishes_nonempty hl rfl).elim
  | left _ shuffle ih =>
    cases hl with
    | done h s =>
      obtain rfl := shuffle_nil_left shuffle
      exact ⟨_, return_on_left h hr, .tail (.refl _) (Rewrite.stutter [] _ s)⟩
    | @step _ next _ s t _ _ hs realizes tail =>
      obtain ⟨raw, path, deduction⟩ := ih tail hr
      exact ⟨_, .step (next := (next, y)) (parallel_steps_iff.mpr (.inl ⟨hs, rfl⟩)) realizes path,
        prepend_reduces (s, t) deduction⟩
  | right _ shuffle ih =>
    cases hr with
    | done h s =>
      obtain rfl := shuffle_nil_left shuffle.comm
      exact ⟨_, return_on_right hl h, .tail (.refl _) (Rewrite.stutter [] _ s)⟩
    | @step _ next _ s t _ _ hs realizes tail =>
      obtain ⟨raw, path, deduction⟩ := ih hl tail
      exact ⟨_, .step (next := (x, next)) (parallel_steps_iff.mpr (.inr ⟨hs, rfl⟩)) realizes path,
        prepend_reduces (s, t) deduction⟩

theorem completed_parallel (left : Machine Store X A) (right : Machine Store Y B) (x : X) (y : Y) :
    (left.parallel right).completed (x, y) = (left.completed x).parallel (right.completed y) := by
  change Behavior.generate ((left.parallel right).Finishes (x, y)) =
    (Behavior.generate (left.Finishes x)).parallel (Behavior.generate (right.Finishes y))
  rw [Behavior.parallel_generate]
  apply Behavior.ext
  intro word result
  constructor
  · rintro ⟨_, ⟨_, path⟩, deduction⟩
    obtain ⟨l, r, merged, hl, hr, shuffle, toPath⟩ := finishes_to_shuffle path
    have nonempty : merged ≠ [] := by
      intro empty
      subst merged
      cases shuffle
      exact finishes_nonempty hl rfl
    exact ⟨merged, ⟨nonempty, l, r, finishes_nonempty hl, finishes_nonempty hr, hl, hr, shuffle⟩,
      toPath.trans deduction⟩
  · rintro ⟨_, ⟨_, l, r, _, _, hl, hr, shuffle⟩, deduction⟩
    obtain ⟨raw, path, toShuffle⟩ := shuffle_to_finishes shuffle hl hr
    exact ⟨raw, ⟨finishes_nonempty path, path⟩, toShuffle.trans deduction⟩

variable {Z : Type z} {C : Type r} {third : Machine Store Z C}

private theorem assoc_steps {x x' : X} {y y' : Y} {z z' : Z} {label : Label Store} :
    ((left.parallel right).parallel third).Steps ((x, y), z) label ((x', y'), z') ↔
      (left.parallel (right.parallel third)).Steps (x, y, z) label (x', y', z') := by
  simp only [parallel_steps_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨step, hy⟩ | ⟨step, hx⟩, hz⟩ | ⟨step, hx, hy⟩)
    · exact .inl ⟨step, hy, hz⟩
    · exact .inr ⟨.inl ⟨step, hz⟩, hx⟩
    · exact .inr ⟨.inr ⟨step, hy⟩, hx⟩
  · rintro (⟨step, hy, hz⟩ | ⟨⟨step, hz⟩ | ⟨step, hy⟩, hx⟩)
    · exact .inl ⟨.inl ⟨step, hy⟩, hz⟩
    · exact .inl ⟨.inr ⟨step, hx⟩, hz⟩
    · exact .inr ⟨step, hx, hy⟩

theorem parallel_assoc_infinite (left : Machine Store X A) (right : Machine Store Y B)
    (third : Machine Store Z C) (x : X) (y : Y) (z : Z) (initial : Store)
    (labels : Nat → Label Store) (stores : Nat → Store) :
    (∃ run : ((left.parallel right).parallel third).InfiniteRun ((x, y), z) initial,
      run.label = labels ∧ run.store = stores) ↔
    (∃ run : (left.parallel (right.parallel third)).InfiniteRun (x, y, z) initial,
      run.label = labels ∧ run.store = stores) := by
  constructor
  · rintro ⟨run, hl, hs⟩
    refine ⟨{ control := fun n => ((run.control n).1.1, (run.control n).1.2, (run.control n).2)
              store := run.store
              label := run.label
              starts := by rw [run.starts]
              initialStore := run.initialStore
              steps := fun n => assoc_steps.mp (run.steps n)
              realizes := run.realizes }, hl, hs⟩
  · rintro ⟨run, hl, hs⟩
    refine ⟨{ control := fun n => (((run.control n).1, (run.control n).2.1), (run.control n).2.2)
              store := run.store
              label := run.label
              starts := by rw [run.starts]
              initialStore := run.initialStore
              steps := fun n => assoc_steps.mpr (run.steps n)
              realizes := run.realizes }, hl, hs⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence
