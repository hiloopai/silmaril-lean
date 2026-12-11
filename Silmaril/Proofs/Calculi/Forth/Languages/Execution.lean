module

public import Silmaril.Calculi.Forth.Languages.Defs

public section

namespace Silmaril.Calculi.Forth.Languages.Proofs

open Presentation

variable (X : Presentation)

private def compiled (ws : List X.sig.Word) : List X.named.model.sig.Word :=
  (nameCode ws).map NamedWord.lower

private theorem compiledCall (x : X.sig.Name) (ws : List X.sig.Word) :
    compiled X (.call x :: ws) = .call (.original x) :: compiled X ws := rfl

private theorem lookupOriginal (n : X.sig.Name) :
    X.named.model.machine.dict (.original n) = (X.machine.dict n).map (compiled X) := by
  simp only [NamedLanguage.model, named]
  cases X.machine.dict n <;> rfl

/-- A branch through a native dictionary entry has an extra return to
empty code before resuming the caller. These pairs of frames can nest. -/
private inductive Frames : List (List X.sig.Word) → List (List X.named.model.sig.Word) → Prop
  | nil : Frames [] []
  | call {ks ts} (ws) : Frames ks ts → Frames (ws :: ks) (compiled X ws :: ts)
  | branch {ks ts} (ws) : Frames ks ts → Frames (ws :: ks) ([] :: compiled X ws :: ts)

private theorem align (n : Nat) (ws : List X.sig.Word) (s : List X.sig.Atom)
    {ks ts} (h : Frames X ks ts) :
    ∃ k, n ≤ k ∧ k ≤ 3 * n ∧
      X.named.model.machine.run k ⟨compiled X ws, s, ts⟩ = X.machine.run n ⟨ws, s, ks⟩ := by
  induction n generalizing ws s ks ts with
  | zero => exact ⟨0, by decide, by decide, rfl⟩
  | succ n ih =>
    cases ws with
    | nil =>
      cases h with
      | nil => exact ⟨n + 1, by omega, by omega, rfl⟩
      | call ws h =>
        obtain ⟨k, hk, hk', eq⟩ := ih ws s h
        exact ⟨k + 1, by omega, by omega, eq⟩
      | branch ws h =>
        obtain ⟨k, hk, hk', eq⟩ := ih ws s h
        exact ⟨k + 2, by omega, by omega, eq⟩
    | cons w ws =>
      cases w with
      | lit a =>
        obtain ⟨k, hk, hk', eq⟩ := ih ws (a :: s) h
        exact ⟨k + 1, by omega, by omega, eq⟩
      | call x =>
        cases hd : X.machine.dict x with
        | none =>
          refine ⟨n + 1, by omega, by omega, ?_⟩
          simp [Machine.run, Machine.step, compiledCall, lookupOriginal, hd]
          rfl
        | some b =>
          obtain ⟨k, hk, hk', eq⟩ := ih b s (.call ws h)
          refine ⟨k + 1, by omega, by omega, ?_⟩
          simpa [Machine.run, Machine.step, compiledCall, lookupOriginal, hd] using eq
      | prim p =>
        cases hp : X.machine.applyPrim p s with
        | error e =>
          refine ⟨n + 2, by omega, by omega, ?_⟩
          simp [Machine.run, Machine.step, compiled, nameCode, nameWord, NamedWord.lower,
            named, NamedLanguage.model, Binding.lower, hp]
          rfl
        | ok t =>
          obtain ⟨k, hk, hk', eq⟩ := ih ws t h
          refine ⟨k + 3, by omega, by omega, ?_⟩
          simpa [Machine.run, Machine.step, compiled, nameCode, nameWord, NamedWord.lower,
            named, NamedLanguage.model, Binding.lower, hp] using eq
      | branch y z =>
        cases s with
        | nil => exact ⟨n + 2, by omega, by omega, rfl⟩
        | cons a s =>
          obtain ⟨k, hk, hk', eq⟩ := ih [.call (if X.machine.test a then y else z)] s (.branch ws h)
          refine ⟨k + 2, by omega, by omega, ?_⟩
          cases ht : X.machine.test a <;>
            simpa [Machine.run, Machine.step, compiled, nameCode, nameWord, NamedWord.lower,
              named, NamedLanguage.model, Binding.lower, ht] using eq

theorem aligned (n : Nat) (ws : List X.sig.Word) (s : List X.sig.Atom) :
    ∃ k, n ≤ k ∧ k ≤ 3 * n ∧
      X.named.run k (nameCode ws) s = X.machine.run n ⟨ws, s, []⟩ :=
  align X n ws s .nil

variable {X} {ws : List X.sig.Word} {s : List X.sig.Atom} {o : Outcome X.sig.Atom} {n : Nat}

theorem forward (h : X.machine.run n ⟨ws, s, []⟩ = some o) :
    X.named.run (3 * n) (nameCode ws) s = some o := by
  obtain ⟨k, _, hk, he⟩ := aligned X n ws s
  exact run_stable (he.trans h) hk

theorem backward (h : X.named.run n (nameCode ws) s = some o) :
    X.machine.run n ⟨ws, s, []⟩ = some o := by
  obtain ⟨k, hk, _, he⟩ := aligned X n ws s
  exact he.symm.trans (run_stable h hk)

theorem evaluation :
    Eval X.machine ⟨ws, s, []⟩ o ↔
      Eval X.named.model.machine ⟨(nameCode ws).map NamedWord.lower, s, []⟩ o := by
  constructor
  · intro e
    obtain ⟨n, hn⟩ := eval_iff_run.mp e
    exact run_sound (forward hn)
  · intro e
    obtain ⟨n, hn⟩ := eval_iff_run.mp e
    exact run_sound (backward hn)

theorem divergence :
    (∀ n, X.machine.run n ⟨ws, s, []⟩ = none) ↔
      (∀ n, X.named.run n (nameCode ws) s = none) := by
  constructor
  · intro h n
    cases hn : X.named.run n (nameCode ws) s with
    | none => rfl
    | some r => cases (h n).symm.trans (backward hn)
  · intro h n
    cases hn : X.machine.run n ⟨ws, s, []⟩ with
    | none => rfl
    | some r => cases (h (3 * n)).symm.trans (forward hn)

end Silmaril.Calculi.Forth.Languages.Proofs
