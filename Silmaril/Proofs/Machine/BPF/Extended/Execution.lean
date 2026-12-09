module

public import Silmaril.Machine.BPF.Extended.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Extended
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {H K σ : Type} {cfg : Config} {p : Program H K}
variable {env env' : Environment H K σ} {s : State σ} {n : Nat}

theorem step_iff (r : StepResult σ) :
    Step cfg p env s r ↔ ∃ choose, Admits cfg p env choose s ∧ step cfg p choose s = r := by
  unfold Step Admits step
  cases dispatch cfg p s with
  | pure t =>
    constructor
    · intro h
      exact ⟨noCalls 0, trivial, h.symm⟩
    · rintro ⟨_, _, h⟩
      exact h.symm
  | call req =>
    constructor
    · rintro ⟨reply, allowed, h⟩
      exact ⟨fun _ => reply, allowed, h.symm⟩
    · rintro ⟨choose, allowed, h⟩
      exact ⟨choose req, allowed, h.symm⟩

theorem follows_of_allowed (d : Driver H K σ) (h : ∀ i req, env req (d i req)) :
    Follows cfg p env d n s := by
  induction n generalizing d s with
  | zero => trivial
  | succ n ih =>
    constructor
    · unfold Admits
      cases dispatch cfg p s with
      | pure => trivial
      | call req => exact h 0 req
    · cases step cfg p (d 0) s with
      | stop => trivial
      | next t => exact ih d.tail (fun i => h (i + 1))

theorem run_sound (d : Driver H K σ) (h : Follows cfg p env d n s) :
    Run cfg p env n s (run cfg p d n s) := by
  induction n generalizing d s with
  | zero => exact .exhausted s
  | succ n ih =>
    rw [Follows] at h
    rw [run]
    cases eq : step cfg p (d 0) s with
    | stop why t => exact .stop ((step_iff _).2 ⟨d 0, h.1, eq⟩)
    | next t =>
      rw [eq] at h
      exact .next ((step_iff _).2 ⟨d 0, h.1, eq⟩) (ih d.tail h.2)

private def prepend (choose : Oracle H K σ) (d : Driver H K σ) : Driver H K σ
  | 0 => choose
  | n + 1 => d n

theorem run_iff (r : RunResult σ) :
    Run cfg p env n s r ↔ ∃ d, Follows cfg p env d n s ∧ run cfg p d n s = r := by
  constructor
  · intro h
    induction h with
    | exhausted s => exact ⟨noCalls, trivial, rfl⟩
    | stop edge =>
      obtain ⟨choose, allowed, eq⟩ := (step_iff _).1 edge
      refine ⟨fun _ => choose, ?_, ?_⟩
      · simp only [Follows, eq, allowed, and_self]
      · simp only [run, eq]
    | next edge _ ih =>
      obtain ⟨choose, allowed, eq⟩ := (step_iff _).1 edge
      obtain ⟨d, follows, result⟩ := ih
      refine ⟨prepend choose d, ?_, ?_⟩
      · rw [Follows, show prepend choose d 0 = choose from rfl, eq]
        exact ⟨allowed, follows⟩
      · rw [run, show prepend choose d 0 = choose from rfl, eq]
        exact result
  · rintro ⟨d, follows, rfl⟩
    exact run_sound d follows

theorem step_mono (h : ∀ req reply, env req reply → env' req reply)
    {r : StepResult σ} (edge : Step cfg p env s r) : Step cfg p env' s r := by
  unfold Step at *
  cases eq : dispatch cfg p s <;> rw [eq] at edge
  · exact edge
  · obtain ⟨reply, allowed, result⟩ := edge
    exact ⟨reply, h _ reply allowed, result⟩

theorem run_mono (h : ∀ req reply, env req reply → env' req reply)
    {r : RunResult σ} (path : Run cfg p env n s r) : Run cfg p env' n s r := by
  induction path with
  | exhausted => exact .exhausted _
  | stop edge => exact .stop (step_mono h edge)
  | next edge _ ih => exact .next (step_mono h edge) ih

theorem run_stop_add {d : Driver H K σ} {why : Stop} {t : State σ}
    (h : run cfg p d n s = .stop why t) (k : Nat) :
    run cfg p d (n + k) s = .stop why t := by
  induction n generalizing s d with
  | zero => cases h
  | succ n ih =>
    rw [Nat.succ_add, run]
    rw [run] at h
    cases eq : step cfg p (d 0) s <;> rw [eq] at h
    · exact ih h
    · exact h

end Silmaril.Proofs.Machine.BPF.Extended
