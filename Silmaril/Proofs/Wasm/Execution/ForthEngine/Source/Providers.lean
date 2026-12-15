module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Providers
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Execution

/-! # Provider transitions preserve the representation in both directions -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Proofs

variable {W E : Type} {p : Program} {r : Resident} {provider : Machine.Provider W E}
  {s : State} {t : Machine.State} {c c' : Config W} {d d' : Machine.Config W}
  {x : Signal} {y : Machine.Action} {sig : Machine.Signal E}

private theorem size_eq (l : Layout p r) (h : Related r s t) : s.size p = t.size := by
  simp only [State.size, Machine.State.size, h.code, h.data, h.saved.length_eq, l.size]

private theorem forward (l : Layout p r) (h : ConfigRel r c d)
    (ho : OpenAgree r c.state d.state x y) (hs : Handles p provider c x c' sig) :
    ∃ d', Machine.Handles provider d y d' sig ∧ ConfigRel r c' d' := by
  cases hs <;> cases y <;> try exact False.elim ho
  case local.done a b =>
    obtain ⟨status, related⟩ := ho
    rw [status]
    exact ⟨_, .local b, related, by simp [Machine.Action.pagesAfter, size_eq l related, h.pages], h.world⟩
  case values.external hp hn _ =>
    obtain ⟨rfl, hc⟩ := ho
    rw [h.world] at hp
    exact ⟨_, .values hp hn, hc _, by simp [reserve, Machine.Action.pagesAfter, h.pages], rfl⟩
  case trap.external hp _ =>
    obtain ⟨rfl, _⟩ := ho
    rw [h.world] at hp
    exact ⟨_, .trap hp, h.state, by simp [reserve, Machine.Action.pagesAfter, h.pages], rfl⟩
  case thrown.external hp _ =>
    obtain ⟨rfl, _⟩ := ho
    rw [h.world] at hp
    exact ⟨_, .thrown hp, h.state, by simp [reserve, Machine.Action.pagesAfter, h.pages], rfl⟩

private theorem backward (l : Layout p r) (h : ConfigRel r c d)
    (ho : OpenAgree r c.state d.state x y) (hs : Machine.Handles provider d y d' sig) :
    ∃ c', Handles p provider c x c' sig ∧ ConfigRel r c' d' := by
  cases hs <;> cases x <;> try exact False.elim ho
  case local.done b a =>
    obtain ⟨status, related⟩ := ho
    rw [← status]
    exact ⟨_, .local a, related, by simp [Machine.Action.pagesAfter, size_eq l related, h.pages], h.world⟩
  case values.external hp hn _ _ =>
    obtain ⟨rfl, hc⟩ := ho
    rw [← h.world] at hp
    exact ⟨_, .values hp hn, hc _, by simp [reserve, Machine.Action.pagesAfter, h.pages], rfl⟩
  case trap.external hp _ _ =>
    obtain ⟨rfl, _⟩ := ho
    rw [← h.world] at hp
    exact ⟨_, .trap hp, h.state, by simp [reserve, Machine.Action.pagesAfter, h.pages], rfl⟩
  case thrown.external hp _ _ =>
    obtain ⟨rfl, _⟩ := ho
    rw [← h.world] at hp
    exact ⟨_, .thrown hp, h.state, by simp [reserve, Machine.Action.pagesAfter, h.pages], rfl⟩

public theorem bisimulation (l : Layout p r) (h : ConfigRel r c d)
    (b : Bounds) (arity : W → Cell → Option (Nat × Nat)) (provider : Machine.Provider W E)
    (permit : Nat → Bool) (sig : Machine.Signal E) :
    (∀ c', Transition p b arity provider permit c c' sig →
      ∃ d', Machine.Transition b arity provider permit d d' sig ∧ ConfigRel r c' d') ∧
    (∀ d', Machine.Transition b arity provider permit d d' sig →
      ∃ c', Transition p b arity provider permit c c' sig ∧ ConfigRel r c' d') := by
  simp only [Transition, Machine.Transition, h.world, h.pages]
  have ho := open_agrees l h.state b (Machine.environment arity permit d)
  exact ⟨fun _ hs => forward l h ho hs, fun _ hs => backward l h ho hs⟩

end Silmaril.Wasm.Execution.ForthEngine.Source.Proofs
