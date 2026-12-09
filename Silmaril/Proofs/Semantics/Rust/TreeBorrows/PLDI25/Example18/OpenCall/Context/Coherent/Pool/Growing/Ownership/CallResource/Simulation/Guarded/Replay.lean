module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Body.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

private theorem append_steps {sourceStep : Step}
    {a b c : Example18.Pool} {xs ys : List Nat}
    (left : Concurrent.PoolSteps sourceStep a xs b) (right : Concurrent.PoolSteps sourceStep b ys c) :
    Concurrent.PoolSteps sourceStep a (xs ++ ys) c := by
  induction left with
  | refl => exact right
  | cons step _ ih => exact .cons step (ih right)

theorem replay_refl {sourceStep : Step} {i : Nat} {p : Example18.Pool} :
    Replay sourceStep i p p :=
  ⟨0, .refl⟩

theorem replay_single {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (step : Concurrent.PoolStep sourceStep p i q) :
    Replay sourceStep i p q :=
  ⟨1, .cons step .refl⟩

theorem replay_safe {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) (safe : Concurrent.PoolSafe sourceStep p) :
    Concurrent.PoolSafe sourceStep q := by
  obtain ⟨_, reached⟩ := replay
  intro _ _ rest _ _ found
  exact safe (append_steps reached rest) found

theorem replay_then_step {sourceStep : Step} {i : Nat} {p q r : Example18.Pool}
    (replay : Replay sourceStep i p q) (step : Concurrent.PoolStep sourceStep q i r) :
    ∃ n : Nat, Concurrent.PoolSteps sourceStep p (List.replicate (n + 1) i) r := by
  obtain ⟨n, reached⟩ := replay
  refine ⟨n, ?_⟩
  rw [← List.replicate_append_replicate (n := n) (m := 1)]
  exact append_steps reached (.cons step .refl)

theorem replay_trans {sourceStep : Step} {i : Nat} {p q r : Example18.Pool}
    (first : Replay sourceStep i p q) (second : Replay sourceStep i q r) :
    Replay sourceStep i p r :=
  let ⟨n, left⟩ := first
  let ⟨m, right⟩ := second
  ⟨n + m, List.replicate_append_replicate ▸ append_steps left right⟩

theorem replay_last {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) :
    p = q ∨ ∃ before, Replay sourceStep i p before ∧ Concurrent.PoolStep sourceStep before i q := by
  obtain ⟨n, run⟩ := replay
  induction n generalizing p with
  | zero => cases run; exact .inl rfl
  | succ n ih =>
    cases run with
    | cons first rest =>
      rcases ih rest with rfl | ⟨before, ⟨m, prefixRun⟩, last⟩
      · exact .inr ⟨p, replay_refl, first⟩
      · exact .inr ⟨before, ⟨m + 1, .cons first prefixRun⟩, last⟩

theorem replay_frame {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) :
    q.threads.length = p.threads.length ∧
      ∀ {j : Nat}, i ≠ j → q.threads[j]? = p.threads[j]? := by
  obtain ⟨n, reached⟩ := replay
  induction n generalizing p with
  | zero => cases reached; exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    cases reached with
    | cons step rest =>
      obtain ⟨length, foreign⟩ := ih rest
      cases step
      exact ⟨length.trans List.length_set, fun apart =>
        (foreign apart).trans (List.getElem?_set_ne apart)⟩

theorem replay_present {sourceStep : Step} {i : Nat} {p q : Example18.Pool}
    (replay : Replay sourceStep i p q) (present : (p.threads[i]?).isSome = true) :
    (q.threads[i]?).isSome = true := by
  have inside : i < p.threads.length := by
    by_cases bound : i < p.threads.length
    · exact bound
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt bound)] at present
  have bound : i < q.threads.length := (replay_frame replay).1.symm ▸ inside
  simp [List.getElem?_eq_getElem bound]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
