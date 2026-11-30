module

public import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Defs

@[expose] public section

namespace Silmaril.Computability.UniformHaltingClock.ExponentialTally

open PolynomialTally

inductive Phase where
  | save | round | double | restore | output | restoreInput
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.save, .round, .double, .restore, .output, .restoreInput}
  complete phase := by cases phase <;> simp

/-- Save the raw input, then double a unary tally once per countdown token.
The input stack holds the current tally between rounds and the scratch stack
holds the saved word below any temporary doubling tokens. -/
def statement {α : Type} (token : α) : Phase → Statement α Phase :=
  let go := fun p => Statement.goto (some p)
  let popInput := Statement.pop .input (Option.map Sum.inl)
  let popScratch := Statement.pop .scratch id
  let popRound := Statement.pop .fuel (Option.map fun _ => Sum.inr false)
  let pushToken := Statement.push .input (fun _ => token)
  let pushTemp := Statement.push .scratch (fun _ => Sum.inr false)
  let present := Option.isSome
  let isTemp := fun m : Memory α => match m with | some (.inr false) => true | _ => false
  let pushRead := Statement.push .scratch (fun m => m.getD (.inr false))
  fun
  | .save => popInput (.branch present (pushRead (go .save)) (pushToken (go .round)))
  | .round => popRound (.branch present (go .double) (go .output))
  | .double => popInput (.branch present (pushTemp (pushTemp (go .double))) (go .restore))
  | .restore => popScratch (.branch isTemp (pushToken (go .restore))
      (.branch present (pushRead (go .round)) (go .round)))
  | .output => popInput (.branch present (pushTicks 1 (go .output)) (go .restoreInput))
  | .restoreInput => popScratch (.branch present
      (.push .input (fun m => (m.getD (.inl token)).elim id (fun _ => token)) (go .restoreInput)) (.goto none))

/-- Expand an existing unary countdown into a power of two. -/
def doubling {α : Type} (token : α) : Preparation α Phase := ⟨inferInstance, .save, statement token⟩

/-- Build the polynomial countdown and then replace it by exactly `2^rounds` ticks. -/
def preparation {α : Type} (token : α) (clock : PolynomialClock) :
    Preparation α (Label clock.degree ⊕ Phase) :=
  (polynomial token clock.coefficient clock.degree).then (doubling token)

/-- Cost of the doubling stage including the two scans of the raw input.
The term `3 * (2^rounds - 1)` counts the geometric sum of round tally sizes. -/
def doublingTime (size rounds : Nat) : Nat :=
  2 * (size + 1) + 3 * (2 ^ rounds - 1) + 3 * rounds + (2 ^ rounds + 2)

/-- Preparation charges both the polynomial countdown and its expansion. -/
def preparationTime (clock : PolynomialClock) (size : Nat) : Nat :=
  preparationBound clock.degree size (clock.budget size) + doublingTime size (clock.budget size)

end Silmaril.Computability.UniformHaltingClock.ExponentialTally
