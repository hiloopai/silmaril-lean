module

public import Silmaril.Sim.MaurerISA.Defs
public import Silmaril.Machine.Execution

public section

namespace Silmaril.Sim.MaurerISA.Proofs

open Silmaril.Semantics.MaurerMachine
open Silmaril.Machine.Execution (run)

variable {α σ ω : Type} (D : Bridge α σ ω)

theorem run_of_fetches (w : List α) (v : Memory σ ω) (h : D.Fetches w (read v)) :
    D.clocked.run (List.replicate w.length ()) v = D.decoded.run w v := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    change D.clocked.run (List.replicate w.length ()) (store (D.clock () (read v))) =
      D.decoded.run w (store (D.step a (read v)))
    cases e : read v with
    | halt s o =>
      exact ih (store (.halt s o)) (by cases w <;> trivial)
    | live s =>
      rw [e] at h
      have eq : D.clock () (.live s) = D.step a (.live s) := by
        simp only [Bridge.clock, Bridge.step, advance, D.agrees a s h.1]
      rw [eq]
      exact ih _ h.2

theorem run_clocked (stepOpt : σ → Option σ) (h : ∀ s, D.next (D.tick s) = stepOpt s)
    (n : Nat) (v : Memory σ ω) :
    (read (D.clocked.run (List.replicate n ()) v)).live? =
      (read v).live?.bind (run stepOpt n) := by
  induction n generalizing v with
  | zero =>
    change (read v).live? = (read v).live?.bind some
    cases (read v).live? <;> rfl
  | succ n ih =>
    change (read (D.clocked.run (List.replicate n ()) (store (D.clock () (read v))))).live? = _
    rw [ih]
    change (D.clock () (read v)).live?.bind _ = _
    cases read v with
    | halt => rfl
    | live s =>
      simp only [Bridge.clock, advance, h, Config.live?, Option.bind_some, run]
      cases stepOpt s <;> rfl

private theorem halt_clock (n : Nat) (s : σ) (o : ω) :
    Word.run D.clock (List.replicate n ()) (.halt s o) = .halt s o := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem reaches_halt (stepOpt : σ → Option σ) (h : ∀ s, D.next (D.tick s) = stepOpt s)
    (s t : σ) (o : ω) (terminal : D.next o = none) :
    (∃ n, Word.run D.clock (List.replicate n ()) (.live s) = .halt t o) ↔
      ∃ k, run stepOpt k s = some t ∧ D.tick t = o := by
  constructor
  · rintro ⟨n, r⟩
    induction n generalizing s with
    | zero => cases r
    | succ n ih =>
      change Word.run D.clock (List.replicate n ()) (D.clock () (.live s)) = _ at r
      cases e : stepOpt s with
      | none =>
        have stopped : D.clock () (.live s) = .halt s (D.tick s) := by
          simp only [Bridge.clock, advance, h, e]
        rw [stopped, halt_clock] at r
        cases r
        exact ⟨0, rfl, rfl⟩
      | some u =>
        have retired : D.clock () (.live s) = .live u := by
          simp only [Bridge.clock, advance, h, e]
        rw [retired] at r
        obtain ⟨k, prefixRun, final⟩ := ih u r
        exact ⟨k + 1, by simp only [run, e, Option.bind_some, prefixRun], final⟩
  · rintro ⟨k, r, final⟩
    refine ⟨k + 1, ?_⟩
    induction k generalizing s with
    | zero =>
      cases Option.some.inj r
      change D.clock () (.live t) = _
      simp only [Bridge.clock, advance, final, terminal]
    | succ k ih =>
      obtain ⟨u, e, rest⟩ := Option.bind_eq_some_iff.mp r
      have retired : D.clock () (.live s) = .live u := by
        simp only [Bridge.clock, advance, h, e]
      change Word.run D.clock (List.replicate (k + 1) ()) (D.clock () (.live s)) = _
      rw [retired]
      exact ih u rest

end Silmaril.Sim.MaurerISA.Proofs
