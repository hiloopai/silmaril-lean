module

public import Silmaril.Computability.UniformHaltingClock.ExponentialTally.Defs

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.ExponentialTally

open Silmaril.Computability.UniformHaltingClock.PolynomialTally hiding Phase statement
open Silmaril.Computability.UniformHaltingClock.ExponentialTally
open Silmaril.Semantics.Operational (StepsN)

variable {α : Type} (token : α)

private abbrev tally (n : Nat) := List.replicate n ()
private abbrev marks (n : Nat) : List (Scratch α) := List.replicate n (.inr false)
private abbrev saved (word : List α) : List (Scratch α) := word.map Sum.inl
private abbrev work (n : Nat) := List.replicate n token

private def Runs (startLabel : Phase) (before : Contents α) (steps : Nat) (finish : Option Phase)
    (after : Contents α) : Prop := ∀ memory, ∃ finalMemory,
  StepsN (doubling token).Edge steps (some startLabel, memory, before) (finish, finalMemory, after)

private theorem one {startLabel : Phase} {finish : Option Phase} {before after : Contents α}
    (step : ∀ memory, ∃ finalMemory,
      (statement token startLabel).eval memory before = (finish, finalMemory, after)) :
    Runs token startLabel before 1 finish after := by
  intro memory
  obtain ⟨finalMemory, result⟩ := step memory
  exact ⟨finalMemory, .cons ⟨startLabel, rfl, result⟩ (.nil _)⟩

private theorem append {Cfg : Type} {step : Cfg → Cfg → Prop} {m n : Nat} {a b c : Cfg}
    (before : StepsN step m a b) (after : StepsN step n b c) : StepsN step (m + n) a c := by
  induction before with
  | nil => simpa using after
  | cons move _ ih => simpa [Nat.succ_add] using StepsN.cons move (ih after)

private theorem Runs.then {token : α} {startLabel middle : Phase} {finish : Option Phase} {before between after : Contents α}
    {m n : Nat} (left : Runs token startLabel before m (some middle) between)
    (right : Runs token middle between n finish after) : Runs token startLabel before (m + n) finish after := by
  intro memory
  obtain ⟨middleMemory, first⟩ := left memory
  obtain ⟨finalMemory, last⟩ := right middleMemory
  exact ⟨finalMemory, append first last⟩

local macro "eval_step" : tactic => `(tactic|
  (simp [Silmaril.Computability.UniformHaltingClock.ExponentialTally.statement, pushTicks,
    Statement.eval, write, contentsOf, List.replicate_succ, List.head?, List.tail, Option.isSome, Option.getD]
      <;> rfl))

private theorem saveRun (word reversed : List α) (rounds : Nat) :
    Runs token .save (contentsOf word (saved reversed) (tally rounds)) (word.length + 1)
      (some .round) (contentsOf (work token 1) (saved (word.reverse ++ reversed)) (tally rounds)) := by
  induction word generalizing reversed with
  | nil => exact one token fun _ => ⟨none, by eval_step⟩
  | cons x xs ih =>
    have edge : Runs token .save (contentsOf (x :: xs) (saved reversed) (tally rounds)) 1
        (some .save) (contentsOf xs (saved (x :: reversed)) (tally rounds)) :=
      one token fun _ => ⟨some (.inl x), by eval_step⟩
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1, Nat.add_assoc] using
      edge.then (ih (x :: reversed))

private theorem pushDoubleRun (word : List α) (count temporary rounds : Nat) :
    Runs token .double (contentsOf (work token count) (marks temporary ++ saved word) (tally rounds))
      (count + 1) (some .restore) (contentsOf [] (marks (temporary + 2 * count) ++ saved word) (tally rounds)) := by
  induction count generalizing temporary with
  | zero => exact one token fun _ => ⟨none, by eval_step⟩
  | succ count ih =>
    have edge : Runs token .double
        (contentsOf (work token (count + 1)) (marks temporary ++ saved word) (tally rounds)) 1
        (some .double) (contentsOf (work token count) (marks (temporary + 2) ++ saved word) (tally rounds)) :=
      one token fun _ => ⟨some (.inl token), by eval_step⟩
    have sumEq : temporary + 2 + 2 * count = temporary + 2 * (count + 1) := by omega
    simpa [sumEq, Nat.add_comm 1, Nat.add_assoc] using edge.then (ih (temporary + 2))

private theorem restoreRun (word : List α) (temporary count rounds : Nat) :
    Runs token .restore (contentsOf (work token count) (marks temporary ++ saved word) (tally rounds))
      (temporary + 1) (some .round) (contentsOf (work token (count + temporary)) (saved word) (tally rounds)) := by
  induction temporary generalizing count with
  | zero =>
    cases word with
    | nil => exact one token fun _ => ⟨none, by eval_step⟩
    | cons x xs => exact one token fun _ => ⟨some (.inl x), by eval_step⟩
  | succ temporary ih =>
    have edge : Runs token .restore
        (contentsOf (work token count) (marks (temporary + 1) ++ saved word) (tally rounds)) 1
        (some .restore) (contentsOf (work token (count + 1)) (marks temporary ++ saved word) (tally rounds)) :=
      one token fun _ => ⟨some (.inr false), by eval_step⟩
    simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using edge.then (ih (count + 1))

private theorem oneRound (word : List α) (count rounds : Nat) :
    Runs token .round (contentsOf (work token count) (saved word) (tally (rounds + 1)))
      (3 * count + 3) (some .round) (contentsOf (work token (2 * count)) (saved word) (tally rounds)) := by
  have edge : Runs token .round (contentsOf (work token count) (saved word) (tally (rounds + 1))) 1
      (some .double) (contentsOf (work token count) (saved word) (tally rounds)) :=
    one token fun _ => ⟨some (.inr false), by eval_step⟩
  have push : Runs token .double (contentsOf (work token count) (saved word) (tally rounds))
      (count + 1) (some .restore) (contentsOf [] (marks (2 * count) ++ saved word) (tally rounds)) := by
    simpa using pushDoubleRun token word count 0 rounds
  have restore : Runs token .restore (contentsOf [] (marks (2 * count) ++ saved word) (tally rounds))
      (2 * count + 1) (some .round) (contentsOf (work token (2 * count)) (saved word) (tally rounds)) := by
    simpa using restoreRun token word (2 * count) 0 rounds
  have cost : 1 + ((count + 1) + (2 * count + 1)) = 3 * count + 3 := by omega
  exact cost ▸ (edge.then (push.then restore))

/-- The geometric series is expressed without subtraction so it also covers a zero tally. -/
private theorem allRounds (word : List α) (rounds count : Nat) :
    ∃ steps, steps + 3 * count = 3 * (2 ^ rounds * count) + 3 * rounds ∧
      Runs token .round (contentsOf (work token count) (saved word) (tally rounds)) steps
        (some .round) (contentsOf (work token (2 ^ rounds * count)) (saved word) []) := by
  induction rounds generalizing count with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    have countEq : 2 ^ (0 : Nat) * count = count := Nat.one_mul _
    rw [countEq]
    intro memory
    exact ⟨memory, .nil _⟩
  | succ rounds ih =>
    obtain ⟨steps, cost, rest⟩ := ih (2 * count)
    have tallyEq : 2 ^ (rounds + 1) * count = 2 ^ rounds * (2 * count) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    refine ⟨3 * count + 3 + steps, ?_, tallyEq.symm ▸ (oneRound token word count rounds).then rest⟩
    rw [tallyEq]
    omega

private theorem outputRun (word : List α) (count fuel : Nat) :
    Runs token .output (contentsOf (work token count) (saved word) (tally fuel)) (count + 1)
      (some .restoreInput) (contentsOf [] (saved word) (tally (fuel + count))) := by
  induction count generalizing fuel with
  | zero => exact one token fun _ => ⟨none, by eval_step⟩
  | succ count ih =>
    have edge : Runs token .output (contentsOf (work token (count + 1)) (saved word) (tally fuel)) 1
        (some .output) (contentsOf (work token count) (saved word) (tally (fuel + 1))) :=
      one token fun _ => ⟨some (.inl token), by eval_step⟩
    simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using edge.then (ih (fuel + 1))

private theorem restoreInputRun (word input : List α) (fuel : Nat) :
    Runs token .restoreInput (contentsOf input (saved word) (tally fuel)) (word.length + 1)
      none (contentsOf (word.reverse ++ input) [] (tally fuel)) := by
  induction word generalizing input with
  | nil => exact one token fun _ => ⟨none, by eval_step⟩
  | cons x xs ih =>
    have edge : Runs token .restoreInput (contentsOf input (saved (x :: xs)) (tally fuel)) 1
        (some .restoreInput) (contentsOf (x :: input) (saved xs) (tally fuel)) :=
      one token fun _ => ⟨some (.inl x), by eval_step⟩
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1, Nat.add_assoc] using
      edge.then (ih (x :: input))

theorem doublingPath (word : List α) (rounds : Nat) (memory : Memory α) :
    ∃ finalMemory, StepsN (doubling token).Edge (doublingTime word.length rounds)
      (some (doubling token).entry, memory, contentsOf word [] (List.replicate rounds ()))
      (none, finalMemory, contentsOf word [] (List.replicate (2 ^ rounds) ())) := by
  let fuel := 2 ^ rounds
  obtain ⟨steps, cost, roundsPath⟩ := allRounds token word.reverse rounds 1
  have save : Runs token .save (contentsOf word [] (tally rounds)) (word.length + 1)
      (some .round) (contentsOf (work token 1) (saved word.reverse) (tally rounds)) := by
    simpa using saveRun token word [] rounds
  have finishRound : Runs token .round (contentsOf (work token fuel) (saved word.reverse) []) 1
      (some .output) (contentsOf (work token fuel) (saved word.reverse) []) :=
    one token fun _ => ⟨none, by eval_step⟩
  have output : Runs token .output (contentsOf (work token fuel) (saved word.reverse) []) (fuel + 1)
      (some .restoreInput) (contentsOf [] (saved word.reverse) (tally fuel)) := by
    simpa using outputRun token word.reverse fuel 0
  have restore : Runs token .restoreInput (contentsOf [] (saved word.reverse) (tally fuel)) (word.length + 1)
      none (contentsOf word [] (tally fuel)) := by
    simpa using restoreInputRun token word.reverse [] fuel
  have roundsPath' : Runs token .round (contentsOf (work token 1) (saved word.reverse) (tally rounds)) steps
      (some .round) (contentsOf (work token fuel) (saved word.reverse) []) := by simpa [fuel] using roundsPath
  have positive : 0 < fuel := Nat.pow_pos (by decide)
  have length : (word.length + 1) + (steps + (1 + ((fuel + 1) + (word.length + 1)))) =
      doublingTime word.length rounds := by
    have cost' : steps + 3 = 3 * fuel + 3 * rounds := by simpa [fuel] using cost
    change _ = 2 * (word.length + 1) + 3 * (fuel - 1) + 3 * rounds + (fuel + 2)
    omega
  have path := (save.then (roundsPath'.then (finishRound.then (output.then restore)))) memory
  exact length ▸ path

end Silmaril.Proofs.Computability.UniformHaltingClock.ExponentialTally
