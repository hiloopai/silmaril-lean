module

public import Silmaril.Machine.BNIL.Ninja.Witness

public section

namespace Silmaril.Proofs.Machine.BNIL.Ninja
open Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Ninja

variable {src : Lift} {l : MemoryLayout} {call : Invocation} {s : State} {tag : UInt64}
  {blocks : Nat} {out : Except String (UInt64 × State)}

private theorem toOption_ok {α : Type} {x : Except String α} {y : α} :
    x.toOption = some y ↔ x = .ok y := by
  cases x <;> simp [Except.toOption]

private theorem ready_iff {v : Vars} {i : Instruction} :
    Witness.ready v i = true ↔ i.ready v := by
  cases i <;> simp [Witness.ready, Instruction.ready, Option.isSome_iff_exists, toOption_ok]

private theorem body_iff {v : Vars} {code : List Instruction} {r : Except String (Vars × State)} :
    Witness.body l tag v s code = some r ↔ Body l tag v s code r := by
  constructor
  · induction code generalizing v s with
    | nil =>
      intro h
      cases h
      exact .done
    | cons i rest ih =>
      rw [Witness.body]
      cases step : i.step l tag v s with
      | ok pair =>
        obtain ⟨v', s'⟩ := pair
        exact fun h => .next step (ih h)
      | error msg =>
        simp only [Bool.and_eq_true, ready_iff, bne_iff_ne]
        split
        · next h =>
          simp only [Bool.and_eq_true, ready_iff, bne_iff_ne] at h
          intro eq
          cases eq
          exact .fault h.1 step h.2
        · intro h; contradiction
  · intro h
    induction h with
    | done => rfl
    | next step _ ih => rw [Witness.body, step]; exact ih
    | fault ready step semantic =>
      simp only [Witness.body, step, Bool.and_eq_true, ready_iff, bne_iff_ne]
      split
      · rfl
      · next h =>
        simp only [Bool.and_eq_true, ready_iff, bne_iff_ne] at h
        exact False.elim (h ⟨ready, semantic⟩)

private theorem follow_sound {pos : Position}
    (h : Witness.follow src l tag blocks pos s = some out) :
    Finishes src l tag pos s out := by
  induction blocks generalizing pos s with
  | zero =>
    cases pos with
    | active => contradiction
    | done => cases h; exact .done
  | succ n ih =>
    cases pos with
    | done => cases h; exact .done
    | active c =>
      rw [Witness.follow] at h
      obtain ⟨b, found, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, joined, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r, body, h⟩ := Option.bind_eq_some_iff.mp h
      cases r with
      | error msg =>
        cases h
        exact .fault found (toOption_ok.mp joined) (body_iff.mp body)
      | ok pair =>
        obtain ⟨v', s'⟩ := pair
        obtain ⟨next, exit, h⟩ := Option.bind_eq_some_iff.mp h
        exact .step found (toOption_ok.mp joined) (body_iff.mp body) exit (ih h)

theorem outcome_sound (ok : outcome? src l call s blocks = some out) :
    Exec src l call s out := by
  obtain ⟨c, started, h⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨c, started, follow_sound h⟩

theorem witness_sound {result : UInt64 × State} (ok : witness src l call s blocks = some result) :
    Exec src l call s (.ok result) := by
  obtain ⟨r, h, hr⟩ := Option.bind_eq_some_iff.mp ok
  rw [toOption_ok.mp hr] at h
  exact outcome_sound h

/-- Every finite derivation, including a trap, has a sufficient source budget. -/
theorem outcome_complete (h : Exec src l call s out) :
    ∃ n, outcome? src l call s n = some out := by
  obtain ⟨c, started, finished⟩ := h
  have aux : ∀ {pos s out}, Finishes src l call.tag pos s out →
      ∃ n, Witness.follow src l call.tag n pos s = some out := by
    intro pos s out deriv
    induction deriv with
    | done => exact ⟨0, rfl⟩
    | fault found joined body =>
      exact ⟨1, by simp only [Witness.follow, found, joined, body_iff.mpr body,
        Except.toOption, Option.bind_eq_bind, Option.bind_some]; rfl⟩
    | step found joined body exit _ ih =>
      obtain ⟨n, rest⟩ := ih
      exact ⟨n + 1, by simp only [Witness.follow, found, joined, body_iff.mpr body,
        Except.toOption, Option.bind_eq_bind, Option.bind_some, exit]; exact rest⟩
  obtain ⟨n, h⟩ := aux finished
  exact ⟨n, Option.bind_eq_some_iff.mpr ⟨c, started, h⟩⟩

theorem outcomes_sound {calls : List Invocation} {result : Except String RunResult}
    (ok : outcomes? src l calls s blocks = some result) : Execs src l calls s result := by
  induction calls generalizing s result with
  | nil => cases ok; exact .nil
  | cons call rest ih =>
    rw [outcomes?] at ok
    obtain ⟨res, h, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases res with
    | error msg => cases ok; exact .fault (outcome_sound h)
    | ok pair =>
      obtain ⟨x, mid⟩ := pair
      obtain ⟨r, tail, ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact .cons (outcome_sound h) (ih tail)

end Silmaril.Proofs.Machine.BNIL.Ninja
