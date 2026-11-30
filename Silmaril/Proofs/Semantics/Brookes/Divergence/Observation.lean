module

public import Silmaril.Semantics.Brookes.Divergence.Defs
public import Silmaril.Semantics.Brookes.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}
variable {machine : Machine Store X A} {x : X} {initial : Store}
variable {left : Machine Store X A} {right : Machine Store Y B}

theorem prefix_mono (run : machine.InfiniteRun x initial) {i j : Nat} (h : i ≤ j) :
    run.prefix i <+: run.prefix j := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem prefix_runs (run : machine.InfiniteRun x initial) (n : Nat) :
    Runs initial (run.prefix n) (run.store n) := by
  induction n with
  | zero =>
    rw [run.initialStore]
    exact .nil _
  | succ n ih =>
    cases h : run.label n with
    | silent =>
      have eq : run.store n = run.store (n + 1) := by simpa [h, Label.Realizes] using run.realizes n
      simpa [Machine.InfiniteRun.prefix, h, Label.trace, ← eq] using ih
    | visible edge =>
      have eq : edge = (run.store n, run.store (n + 1)) := by
        simpa [h, Label.Realizes] using run.realizes n
      simp only [Machine.InfiniteRun.prefix, h, Label.trace, eq]
      exact Runs.append_iff.mpr ⟨_, ih, .cons (.nil _)⟩

theorem productive_or_eventually_silent (run : machine.InfiniteRun x initial) :
    run.Productive ∨ ∃ n, ∀ k ≥ n, run.label k = .silent := by
  classical
  by_cases h : ∃ n, ∀ k ≥ n, run.label k = .silent
  · exact Or.inr h
  · left
    intro n
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨n, fun k hk => ?_⟩
    cases he : run.label k with
    | silent => rfl
    | visible edge => exact (hn ⟨k, hk, edge, he⟩).elim

theorem noBehavior_of_observationsLE {p : Machine Store X A} {q : Machine Store Y A}
    {y : Y} (h : p.ObservationsLE x q y) (hq : q.NoBehavior y initial) :
    p.NoBehavior x initial := by
  constructor
  · rintro ⟨final, result, returned⟩
    exact hq.1 ⟨final, result, h.1 returned⟩
  · rintro ⟨run⟩
    rcases productive_or_eventually_silent run with hp | ⟨n, hs⟩
    · obtain ⟨other, _, _⟩ := h.2.1 initial (fun trace => ∃ n, run.prefix n = trace)
        ⟨run, hp, fun _ => Iff.rfl⟩
      exact hq.2 ⟨other⟩
    · obtain ⟨other, _, _, _⟩ := h.2.2 initial (run.prefix n) ⟨run, n, rfl, hs⟩
      exact hq.2 ⟨other⟩

theorem parallel_steps_iff {pair next : X × Y} {label : Label Store} :
    (left.parallel right).Steps pair label next ↔
      (left.Steps pair.1 label next.1 ∧ next.2 = pair.2) ∨
      (right.Steps pair.2 label next.2 ∧ next.1 = pair.1) := by
  cases h₁ : left.inspect pair.1 <;> cases h₂ : right.inspect pair.2 <;>
    simp [Machine.parallel, Machine.Steps, h₁, h₂]

theorem parallel_finishes {pair : X × Y} {trace : Trace Store} {a : A × B}
    (h : (left.parallel right).Finishes pair trace a) :
    (∃ l, left.Finishes pair.1 l a.1) ∧ (∃ r, right.Finishes pair.2 r a.2) := by
  induction h with
  | @done pair a h s =>
    cases h₁ : left.inspect pair.1 <;> cases h₂ : right.inspect pair.2 <;>
      simp only [Machine.parallel, h₁, h₂] at h
    case inl.inl =>
      cases h
      exact ⟨⟨_, .done h₁ s⟩, ⟨_, .done h₂ s⟩⟩
    all_goals cases h
  | step hs hr _ ih =>
    obtain ⟨⟨l, hl⟩, ⟨r, hr'⟩⟩ := ih
    rcases parallel_steps_iff.mp hs with ⟨hstep, heq⟩ | ⟨hstep, heq⟩
    · exact ⟨⟨_, .step hstep hr hl⟩, ⟨r, heq ▸ hr'⟩⟩
    · exact ⟨⟨l, heq ▸ hl⟩, ⟨_, .step hstep hr hr'⟩⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence
