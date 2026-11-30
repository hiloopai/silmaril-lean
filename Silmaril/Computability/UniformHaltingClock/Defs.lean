module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Size
public import Silmaril.Computability.MeasuredFamily.StepMachine.Thms
import Mathlib.Data.Fintype.Option

/-! Uniform Nat-input recognition and decision, measured in TM2 transitions. -/

@[expose] public section

namespace Silmaril.Computability.UniformHaltingClock

open Silmaril.Semantics.Operational (StepsN)

inductive InputEncoding where
  | binary
  | unary

/-- Binary is least significant bit first, with no redundant most significant zeros.
Both encodings use the empty word for zero. Unary uses one `true` per successor. -/
def InputEncoding.word : InputEncoding → Nat → List Bool
  | .binary => Nat.bits
  | .unary => Computability.unaryEncodeNat

def InputEncoding.size (encoding : InputEncoding) (n : Nat) : Nat :=
  (encoding.word n).length

/-- Fixed finite TM2 code. A decider reads its answer from finite control when it halts.
A recognizer signals membership by halting. -/
structure Program where
  tm : Turing.FinTM2
  finiteAlphabet : ∀ k, Fintype (tm.Γ k)
  inputSymbol : Bool ≃ tm.Γ tm.k₀
  answer : tm.σ → Bool

namespace Program

abbrev Path (program : Program) :=
  StepsN (fun current next => program.tm.step current = some next)

def machine (program : Program) (encoding : InputEncoding) : StepMachine Nat program.tm.Cfg where
  initial n := Turing.initList program.tm ((encoding.word n).map program.inputSymbol)
  step := program.tm.step

/-- A first halt after exactly `steps` transitions, with the specified Boolean result. -/
def Returns (program : Program) (encoding : InputEncoding) (n : Nat) (result : Bool)
    (steps : Nat) : Prop :=
  ∃ final, program.Path steps ((program.machine encoding).initial n) final ∧
    program.tm.step final = none ∧ program.answer final.var = result

/-- Keep the source actions and redirect rejecting halts to the new loop label. -/
def acceptOnlyStmt (program : Program) :
    Turing.TM2.Stmt program.tm.Γ program.tm.Λ program.tm.σ →
    Turing.TM2.Stmt program.tm.Γ (Option program.tm.Λ) program.tm.σ
  | .push k f q => .push k f (program.acceptOnlyStmt q)
  | .peek k f q => .peek k f (program.acceptOnlyStmt q)
  | .pop k f q => .pop k f (program.acceptOnlyStmt q)
  | .load f q => .load f (program.acceptOnlyStmt q)
  | .branch f q r => .branch f (program.acceptOnlyStmt q) (program.acceptOnlyStmt r)
  | .goto f => .goto (fun v => some (f v))
  | .halt => .branch program.answer .halt (.goto (fun _ => none))

/-- Convert a Boolean decider into a machine whose only halts are accepting. -/
def acceptOnly (program : Program) : Program :=
  letI := program.tm.ΛFin
  { tm := { program.tm with
      Λ := Option program.tm.Λ
      ΛFin := inferInstance
      main := some program.tm.main
      m := fun
        | some label => program.acceptOnlyStmt (program.tm.m label)
        | none => .goto (fun _ => none) }
    finiteAlphabet := program.finiteAlphabet
    inputSymbol := program.inputSymbol
    answer := program.answer }

end Program

/-- The measured family consists of the inputs to the fixed code in `Program.machine`. -/
def inputFamily (encoding : InputEncoding) (language : Nat → Prop) : MeasuredFamily Nat Nat where
  program := id
  truth := language
  size := encoding.size

inductive ClockKind where
  | polynomial
  | exponential

def ClockKind.budget : ClockKind → PolynomialClock → Nat → Nat
  | .polynomial => PolynomialClock.budget
  | .exponential => PolynomialClock.exponentialBudget

/-- One fixed machine halts exactly on members and meets one clock on those inputs. -/
def HasClockedRecognizer (kind : ClockKind) (encoding : InputEncoding) (language : Nat → Prop) :
    Prop :=
  ∃ program : Program, ∃ clock : PolynomialClock,
    (inputFamily encoding language).Recognizes (program.machine encoding).haltCost ∧
    (inputFamily encoding language).BoundedBy (program.machine encoding).haltCost
      (kind.budget clock)

/-- One fixed machine halts with the correct answer within one clock on every input. -/
def HasTimeDecider (kind : ClockKind) (encoding : InputEncoding) (language : Nat → Prop) : Prop :=
  ∃ program : Program, ∃ clock : PolynomialClock, ∀ n, ∃ result steps,
    program.Returns encoding n result steps ∧ steps ≤ kind.budget clock (encoding.size n) ∧
    (result = true ↔ language n)

/-- A checked implementation of a particular deadline and bounded simulation.
The first phase constructs the deadline as a unary tally on `fuelStack`. The second
phase decides whether the source halts within that inclusive deadline, including
on timeout. The overhead budget charges both phases in the input size and numeric fuel. -/
structure ClockedSimulation (source : Program) (encoding : InputEncoding)
    (kind : ClockKind) (clock : PolynomialClock) where
  decider : Program
  fuelStack : decider.tm.K
  simulationEntry : decider.tm.Λ
  overhead : PolynomialClock
  runs : ∀ n,
    let fuel := kind.budget clock (encoding.size n)
    ∃ setupSteps simulationSteps ready final,
      decider.Path setupSteps ((decider.machine encoding).initial n) ready ∧
      ready.l = some simulationEntry ∧ (ready.stk fuelStack).length = fuel ∧
      decider.Path simulationSteps ready final ∧ decider.tm.step final = none ∧
      decider.answer final.var = (source.machine encoding).simulator.run n fuel ∧
      setupSteps + simulationSteps ≤ overhead.budget (encoding.size n + fuel)

/-- Compilation specializes a fixed source and clock into a fixed decider.
Its contract includes the on-input clock construction cost. -/
def ClockCompiler (kind : ClockKind) (encoding : InputEncoding) :=
  (source : Program) → (clock : PolynomialClock) → ClockedSimulation source encoding kind clock

end Silmaril.Computability.UniformHaltingClock
