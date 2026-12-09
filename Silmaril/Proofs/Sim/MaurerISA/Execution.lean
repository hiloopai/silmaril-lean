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

end Silmaril.Sim.MaurerISA.Proofs
