module

public import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Defs

@[expose] public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally

open Silmaril.Computability.UniformHaltingClock.PolynomialTally
open Silmaril.Semantics.Operational (StepsN)

variable {α : Type} {degree : Nat}

abbrev Config (α : Type) (degree : Nat) := Configuration α (Label degree)

abbrev Edge (token : α) (coefficient : Nat) (start final : Config α degree) : Prop :=
  (polynomial token coefficient degree).Edge start final

private def Runs (token : α) (coefficient : Nat) (start : Label degree) (before : Contents α)
    (time : Nat) (finish : Option (Label degree)) (after : Contents α) : Prop :=
  ∀ memory, ∃ finalMemory,
    StepsN (Edge token coefficient) time (some start, memory, before) (finish, finalMemory, after)

private theorem one {token : α} {coefficient : Nat} {start : Label degree} {before after : Contents α}
    {finish : Option (Label degree)}
    (effect : ∀ memory, ∃ finalMemory, (statement token coefficient start).eval memory before =
      (finish, finalMemory, after)) : Runs token coefficient start before 1 finish after :=
  fun memory => let ⟨finalMemory, eq⟩ := effect memory; ⟨finalMemory, .cons ⟨start, rfl, eq⟩ (.nil _)⟩

private theorem append {cfg : Type} {edge : cfg → cfg → Prop} {m n} {a b c : cfg}
    (left : StepsN edge m a b) (right : StepsN edge n b c) : StepsN edge (m + n) a c := by
  induction left with
  | nil => simpa using right
  | cons step _ ih => simpa [Nat.succ_add] using StepsN.cons step (ih right)

private theorem Runs.then {token : α} {c : Nat} {start middle : Label degree} {finish : Option (Label degree)}
    {input midpoint output : Contents α} {m n : Nat}
    (a : Runs token c start input m (some middle) midpoint)
    (b : Runs token c middle midpoint n finish output) :
    Runs token c start input (m + n) finish output := by
  intro memory
  obtain ⟨memory', left⟩ := a memory
  obtain ⟨memory'', right⟩ := b memory'
  exact ⟨memory'', append left right⟩

private abbrev baseWord (token : α) (n : Nat) := List.replicate n token
private abbrev units (n : Nat) := List.replicate n ()
private abbrev counters (n : Nat) : List (Scratch α) := List.replicate n (.inr true)
private abbrev temps (n : Nat) : List (Scratch α) := List.replicate n (.inr false)
private abbrev saved (word : List α) : List (Scratch α) := word.map Sum.inl

private theorem evalPushTicks {Label : Type} (n : Nat) (next : Statement α Label) (m : Memory α)
    (i : List α) (s : List (Scratch α)) (f : List Unit) :
    (pushTicks n next).eval m (contentsOf i s f) = next.eval m (contentsOf i s (units n ++ f)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (pushTicks n next).eval m (contentsOf i s (() :: f)) = _
    simpa [List.replicate_succ', List.append_assoc] using ih (() :: f)

local macro "eval_step" : tactic => `(tactic|
  (simp [statement, pushTicks, Statement.eval, write, contentsOf, List.replicate_succ,
    List.head?, List.tail, Option.isSome, Option.getD] <;> rfl))

private theorem saveRun (token : α) (c : Nat) (j : Fin (degree + 1))
    (word reversed : List α) (fuel : Nat) :
    Runs token c (.save, j) (contentsOf word (saved reversed) (units fuel)) (word.length + 1)
      (some (.base, j)) (contentsOf [] (saved (word.reverse ++ reversed)) (units (fuel + word.length + 1))) := by
  induction word generalizing reversed fuel with
  | nil => exact one fun _ => ⟨none, by eval_step⟩
  | cons head tail ih =>
    have edge : Runs token c (.save, j) (contentsOf (head :: tail) (saved reversed) (units fuel)) 1
        (some (.save, j)) (contentsOf tail (saved (head :: reversed)) (units (fuel + 1))) :=
      one fun _ => ⟨some (.inl head), by eval_step⟩
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1, Nat.add_assoc] using
      edge.then (ih (head :: reversed) (fuel + 1))

private theorem baseRun (token : α) (c : Nat) (j : Fin (degree + 1))
    (word : List α) (fuel base : Nat) :
    Runs token c (.base, j) (contentsOf (baseWord token base) (saved word) (units fuel)) (fuel + 1)
      (some (.multiply, j)) (contentsOf (baseWord token (base + fuel)) (.inr true :: saved word) []) := by
  induction fuel generalizing base with
  | zero => exact one fun _ => ⟨none, by eval_step⟩
  | succ fuel ih =>
    have edge : Runs token c (.base, j) (contentsOf (baseWord token base) (saved word) (units (fuel + 1))) 1
        (some (.base, j)) (contentsOf (baseWord token (base + 1)) (saved word) (units fuel)) :=
      one fun _ => ⟨some (.inr false), by eval_step⟩
    simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using edge.then (ih (base + 1))

private theorem copyBaseRun (token : α) (c : Nat) (j : Fin (degree + 1)) (tail : List (Scratch α))
    (base copied fuel : Nat) :
    Runs token c (.copyBase, j) (contentsOf (baseWord token base) (temps copied ++ tail) (units fuel))
      (base + 1) (some (.restoreBase, j)) (contentsOf [] (temps (copied + base) ++ tail) (units (fuel + base))) := by
  induction base generalizing copied fuel with
  | zero => exact one fun _ => ⟨none, by eval_step⟩
  | succ base ih =>
    have edge : Runs token c (.copyBase, j)
        (contentsOf (baseWord token (base + 1)) (temps copied ++ tail) (units fuel)) 1
        (some (.copyBase, j)) (contentsOf (baseWord token base) (temps (copied + 1) ++ tail) (units (fuel + 1))) :=
      one fun _ => ⟨some (.inl token), by eval_step⟩
    simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using edge.then (ih (copied + 1) (fuel + 1))

private theorem restoreBaseRun (token : α) (c : Nat) (j : Fin (degree + 1)) (tail : List (Scratch α))
    (safe : tail.head? ≠ some (.inr false)) (copied base fuel : Nat) :
    Runs token c (.restoreBase, j) (contentsOf (baseWord token base) (temps copied ++ tail) (units fuel))
      (copied + 1) (some (.multiply, j)) (contentsOf (baseWord token (base + copied)) tail (units fuel)) := by
  induction copied generalizing base with
  | zero =>
    apply one
    intro _
    cases tail with
    | nil => exact ⟨none, by eval_step⟩
    | cons hd rest =>
      cases hd with
      | inl bit => exact ⟨some (.inl bit), by eval_step⟩
      | inr tag =>
        cases tag
        · exact (safe rfl).elim
        · exact ⟨some (.inr true), by eval_step⟩
  | succ copied ih =>
    have edge : Runs token c (.restoreBase, j)
        (contentsOf (baseWord token base) (temps (copied + 1) ++ tail) (units fuel)) 1
        (some (.restoreBase, j)) (contentsOf (baseWord token (base + 1)) (temps copied ++ tail) (units fuel)) :=
      one fun _ => ⟨some (.inr false), by eval_step⟩
    simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using edge.then (ih (base + 1))

private theorem multiplyRun (token : α) (c : Nat) (j : Fin (degree + 1)) (positive : j.val ≠ 0)
    (word : List α) (base count fuel : Nat) :
    Runs token c (.multiply, j)
      (contentsOf (baseWord token base) (counters count ++ saved word) (units fuel))
      ((2 * base + 3) * count + 1) (some (.nextPower, j))
      (contentsOf (baseWord token base) (saved word) (units (fuel + base * count))) := by
  induction count generalizing fuel with
  | zero =>
    cases word with
    | nil => exact one fun _ => ⟨none, by
        simp [statement, positive, Statement.eval, write, contentsOf, List.head?, List.tail, Option.isSome]
        rfl⟩
    | cons bit rest => exact one fun _ => ⟨some (.inl bit), by
        simp [statement, positive, Statement.eval, write, contentsOf, List.head?, List.tail, Option.isSome]
        rfl⟩
  | succ count ih =>
    let tail := counters count ++ saved word
    have edge : Runs token c (.multiply, j)
        (contentsOf (baseWord token base) (counters (count + 1) ++ saved word) (units fuel)) 1
        (some (.copyBase, j)) (contentsOf (baseWord token base) tail (units fuel)) :=
      one fun _ => ⟨some (.inr true), by
        simp [statement, positive, Statement.eval, write, contentsOf, List.replicate_succ, tail,
          List.head?, List.tail]
        rfl⟩
    have safe : tail.head? ≠ some (.inr false) := by
      cases count <;> cases word <;> simp [tail, List.replicate_succ]
    have copy : Runs token c (.copyBase, j) (contentsOf (baseWord token base) tail (units fuel))
        (base + 1) (some (.restoreBase, j)) (contentsOf [] (temps base ++ tail) (units (fuel + base))) := by
      simpa using copyBaseRun token c j tail base 0 fuel
    have restore : Runs token c (.restoreBase, j) (contentsOf [] (temps base ++ tail) (units (fuel + base)))
        (base + 1) (some (.multiply, j)) (contentsOf (baseWord token base) tail (units (fuel + base))) := by
      simpa using restoreBaseRun token c j tail safe base 0 (fuel + base)
    have run := (edge.then (copy.then restore)).then (ih (fuel + base))
    simp only [Nat.mul_succ]
    convert run using 1 <;> first | omega | simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem nextPowerRun (token : α) (c : Nat) (j : Fin (degree + 1)) (word : List α)
    (base count fuel : Nat) :
    Runs token c (.nextPower, j)
      (contentsOf (baseWord token base) (counters count ++ saved word) (units fuel)) (fuel + 1)
      (some (.multiply, previous j)) (contentsOf (baseWord token base) (counters (count + fuel) ++ saved word) []) := by
  induction fuel generalizing count with
  | zero => exact one fun _ => ⟨none, by eval_step⟩
  | succ fuel ih =>
    have edge : Runs token c (.nextPower, j)
        (contentsOf (baseWord token base) (counters count ++ saved word) (units (fuel + 1))) 1
        (some (.nextPower, j)) (contentsOf (baseWord token base) (counters (count + 1) ++ saved word) (units fuel)) :=
      one fun _ => ⟨some (.inr false), by eval_step⟩
    simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using edge.then (ih (count + 1))

private theorem powersRun (token : α) (c : Nat) (j : Fin (degree + 1)) (word : List α)
    (base count : Nat) (positive : 0 < base) :
    ∃ time last : Nat, ∃ zero : Fin (degree + 1), zero.val = 0 ∧ last = base ^ j.val * count ∧
      time ≤ j.val * (6 * last + 2) ∧
      Runs token c (.multiply, j)
        (contentsOf (baseWord token base) (counters count ++ saved word) []) time
        (some (.multiply, zero)) (contentsOf (baseWord token base) (counters last ++ saved word) []) := by
  generalize valueEq : j.val = remaining
  induction remaining generalizing j count with
  | zero => exact ⟨0, count, j, valueEq, by simp, Nat.zero_le _, fun m => ⟨m, .nil _⟩⟩
  | succ remaining ih =>
    have jpos : j.val ≠ 0 := by omega
    have prev : (previous j).val = remaining := by
      change j.val - 1 = remaining
      omega
    obtain ⟨time, last, zero, zeroEq, lastEq, timeBound, rest⟩ := ih (previous j) (base * count) prev
    have multiply : Runs token c (.multiply, j)
        (contentsOf (baseWord token base) (counters count ++ saved word) []) ((2 * base + 3) * count + 1)
        (some (.nextPower, j)) (contentsOf (baseWord token base) (saved word) (units (base * count))) := by
      simpa using multiplyRun token c j jpos word base count 0
    have next : Runs token c (.nextPower, j)
        (contentsOf (baseWord token base) (saved word) (units (base * count))) (base * count + 1)
        (some (.multiply, previous j)) (contentsOf (baseWord token base) (counters (base * count) ++ saved word) []) := by
      simpa using nextPowerRun token c j word base 0 (base * count)
    have countLe : count ≤ base * count := Nat.le_mul_of_pos_left _ positive
    have productLe : base * count ≤ last := by
      rw [lastEq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
    have algebra : (2 * base + 3) * count = 2 * (base * count) + 3 * count := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have stageBound : ((2 * base + 3) * count + 1) + (base * count + 1) ≤ 6 * last + 2 := by omega
    refine ⟨_, last, zero, zeroEq, ?_, ?_, (multiply.then next).then rest⟩
    · simpa [Nat.pow_succ, Nat.mul_assoc] using lastEq
    · simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (remaining * (6 * last + 2))] using
        Nat.add_le_add stageBound timeBound

private theorem scaleRun (token : α) (c : Nat) (j : Fin (degree + 1)) (word : List α)
    (base count fuel : Nat) :
    Runs token c (.scale, j)
      (contentsOf (baseWord token base) (counters count ++ saved word) (units fuel)) (count + 1)
      (some (.clearBase, j)) (contentsOf (baseWord token base) (saved word) (units (fuel + c * count))) := by
  induction count generalizing fuel with
  | zero =>
    cases word with
    | nil => exact one fun _ => ⟨none, by eval_step⟩
    | cons bit rest => exact one fun _ => ⟨some (.inl bit), by eval_step⟩
  | succ count ih =>
    have edge : Runs token c (.scale, j)
        (contentsOf (baseWord token base) (counters (count + 1) ++ saved word) (units fuel)) 1
        (some (.scale, j)) (contentsOf (baseWord token base) (counters count ++ saved word) (units (fuel + c))) := by
      apply one
      intro _
      refine ⟨some (.inr true), ?_⟩
      simp [statement, Statement.eval, write, contentsOf, List.replicate_succ, List.head?, List.tail]
      change (pushTicks c (Statement.goto (some (Phase.scale, j)))).eval (some (.inr true))
        (contentsOf (baseWord token base) (counters count ++ saved word) (units fuel)) = _
      rw [evalPushTicks]
      have length : units c ++ units fuel = units (fuel + c) := by
        change List.replicate c () ++ List.replicate fuel () = List.replicate (fuel + c) ()
        rw [← List.replicate_add, Nat.add_comm]
      exact congrArg (fun ticks => (some (Phase.scale, j), some (Sum.inr true : Scratch α),
        contentsOf (baseWord token base) (counters count ++ saved word) ticks)) length
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using edge.then (ih (fuel + c))

private theorem clearBaseRun (token : α) (c : Nat) (j : Fin (degree + 1)) (word : List α)
    (base fuel : Nat) :
    Runs token c (.clearBase, j) (contentsOf (baseWord token base) (saved word) (units fuel)) (base + 1)
      (some (.restoreInput, j)) (contentsOf [] (saved word) (units fuel)) := by
  induction base with
  | zero => exact one fun _ => ⟨none, by eval_step⟩
  | succ base ih =>
    have edge : Runs token c (.clearBase, j)
        (contentsOf (baseWord token (base + 1)) (saved word) (units fuel)) 1
        (some (.clearBase, j)) (contentsOf (baseWord token base) (saved word) (units fuel)) :=
      one fun _ => ⟨some (.inl token), by eval_step⟩
    simpa [Nat.add_comm 1, Nat.add_assoc] using edge.then ih

private theorem restoreInputRun (token : α) (c : Nat) (j : Fin (degree + 1)) (word input : List α)
    (fuel : Nat) :
    Runs token c (.restoreInput, j) (contentsOf input (saved word) (units fuel)) (word.length + 1)
      none (contentsOf (word.reverse ++ input) [] (units fuel)) := by
  induction word generalizing input with
  | nil => exact one fun _ => ⟨none, by eval_step⟩
  | cons bit word ih =>
    have edge : Runs token c (.restoreInput, j) (contentsOf input (saved (bit :: word)) (units fuel)) 1
        (some (.restoreInput, j)) (contentsOf (bit :: input) (saved word) (units fuel)) :=
      one fun _ => ⟨some (.inl bit), by eval_step⟩
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1, Nat.add_assoc] using edge.then (ih (bit :: input))

/-- At preparation exit the raw word is restored and the numeric deadline is
materialized. The cost is linear in the length and deadline for fixed degree. -/
theorem prepareWord (token : α) (coefficient degree : Nat) (positive : 0 < coefficient) (word : List α) :
    ∃ time memory,
      StepsN (Edge token coefficient) time (some (.save, first degree), none, contentsOf word [] [])
        (none, memory, contentsOf word [] (List.replicate (coefficient * (word.length + 1) ^ degree) ())) ∧
      time ≤ preparationBound degree word.length (coefficient * (word.length + 1) ^ degree) := by
  let base := word.length + 1
  let count := base ^ degree
  let fuel := coefficient * count
  let j := first degree
  obtain ⟨time, last, zero, zeroEq, lastEq, timeBound, powers⟩ :=
    powersRun token coefficient j word.reverse base 1 (Nat.succ_pos _)
  have lastCount : last = count := by simpa [j, first, count] using lastEq
  rw [lastCount] at powers timeBound
  have save : Runs token coefficient (.save, j) (contentsOf word [] []) base
      (some (.base, j)) (contentsOf [] (saved word.reverse) (units base)) := by
    simpa [base] using saveRun token coefficient j word [] 0
  have seed : Runs token coefficient (.base, j) (contentsOf [] (saved word.reverse) (units base)) (base + 1)
      (some (.multiply, j)) (contentsOf (baseWord token base) (counters 1 ++ saved word.reverse) []) := by
    simpa using baseRun token coefficient j word.reverse base 0
  have advance : Runs token coefficient (.multiply, zero)
      (contentsOf (baseWord token base) (counters count ++ saved word.reverse) []) 1 (some (.scale, zero))
      (contentsOf (baseWord token base) (counters count ++ saved word.reverse) []) :=
    one fun memory => ⟨memory, by simp [statement, zeroEq, Statement.eval]⟩
  have scaled : Runs token coefficient (.scale, zero)
      (contentsOf (baseWord token base) (counters count ++ saved word.reverse) []) (count + 1)
      (some (.clearBase, zero)) (contentsOf (baseWord token base) (saved word.reverse) (units fuel)) := by
    simpa [fuel] using scaleRun token coefficient zero word.reverse base count 0
  have cleared := clearBaseRun token coefficient zero word.reverse base fuel
  have restored : Runs token coefficient (.restoreInput, zero)
      (contentsOf [] (saved word.reverse) (units fuel)) (word.length + 1) none (contentsOf word [] (units fuel)) := by
    simpa using restoreInputRun token coefficient zero word.reverse [] fuel
  obtain ⟨memory, path⟩ := (save.then (seed.then (powers.then (advance.then (scaled.then (cleared.then restored)))))) none
  refine ⟨_, memory, path, ?_⟩
  have countLe : count ≤ fuel := Nat.le_mul_of_pos_left _ positive
  have each : 6 * count + 2 ≤ 6 * (word.length + fuel + 1) := by omega
  have powerBound : time ≤ degree * (6 * (word.length + fuel + 1)) :=
    timeBound.trans (Nat.mul_le_mul_left _ each)
  have combined : degree * (6 * (word.length + fuel + 1)) + 12 * (word.length + fuel + 1) =
      preparationBound degree word.length fuel := by
    simp only [preparationBound, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 6 degree]
  change _ ≤ preparationBound degree word.length fuel
  rw [← combined]
  dsimp [base]
  omega

end Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally
