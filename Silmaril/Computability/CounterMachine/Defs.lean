module

public import Mathlib.Computability.Partrec

/-!
# Deterministic counter machines

A `k`-counter machine, or Minsky machine, is a deterministic finite control over `k`
counters holding natural numbers. Each control state carries one instruction: add one to
a counter, branch on a counter (subtract one and continue when it is positive, jump
elsewhere when it is zero), or halt. The model is Minsky's program machine,
restricted to the two counter operations (Marvin L. Minsky, *Computation: Finite and
Infinite Machines*, Prentice-Hall, 1967, Chapter 11).

Neither Mathlib nor CSLib carries this model. CSLib's `Cslib.URM` is the
Shepherdson–Sturgis unlimited register machine: unboundedly many registers, a program
counter over an instruction list, and the primitives zero, successor, transfer and
jump-on-equal. A counter machine instead has a fixed counter count, a finite control
rather than a program counter, and takes decrement-or-branch as a primitive. Mathlib's
`Turing.TM0`–`TM2` are tape machines. So the model is defined here.

## Conventions

`step` is a partial function on configurations: `none` is the halt. A run that executes
`n` instructions and then meets a halt *first halts at step `n + 1`*; the halt itself
counts, as in `Silmaril.Computability.BusyBeaver`. Counter contents are a function
`Fin k → Nat`, so `Function.update` is the counter write.

The run algebra (`Dynamics`) is stated for a bare step function. It is shared by the
`k`-counter model here and by the two-counter specialization in
`Silmaril.Computability.CounterMachine.Two`, whose bridge to this model is a corollary
of the simulation transfer theorems in `Thms`.
-/

@[expose] public section

namespace Silmaril.Computability.CounterMachine

/-! ## Deterministic runs of a partial step function -/

namespace Dynamics

variable {σ : Type}

/-- An executed prefix either ends at a live configuration, or halts with the fuel it
did not use and the configuration it halted in. -/
inductive Result (σ : Type) where
  | running (config : σ)
  | halted (remaining : Nat) (last : σ)
  deriving DecidableEq, Repr

/-- Relabel both outcomes of a run. -/
def Result.map {τ : Type} (f : σ → τ) : Result σ → Result τ
  | .running config => .running (f config)
  | .halted remaining last => .halted remaining (f last)

/-- Run at most `fuel` steps, returning as soon as the machine halts. The halting step
itself consumes one unit of fuel. -/
def runFor (step : σ → Option σ) : Nat → σ → Result σ
  | 0, c => .running c
  | fuel + 1, c =>
    match step c with
    | some next => runFor step fuel next
    | none => .halted fuel c

/-- The configuration after `n` steps, if the machine has not halted earlier. -/
def iterate (step : σ → Option σ) : Nat → σ → Option σ
  | 0, c => some c
  | n + 1, c => (step c).bind (iterate step n)

/-- The first halt happens at step `n` exactly when `n - 1` steps succeed and the next
step halts. -/
def FirstHalt (step : σ → Option σ) (c : σ) : Nat → Prop
  | 0 => False
  | n + 1 => ∃ last, iterate step n c = some last ∧ step last = none

/-- The run from `c` reaches `last` and halts there. -/
def HaltsWith (step : σ → Option σ) (c last : σ) : Prop :=
  ∃ n, iterate step n c = some last ∧ step last = none

/-- Find the exact first-halt time within `fuel` steps, if the machine halts that soon. -/
def haltWithin (step : σ → Option σ) (fuel : Nat) (c : σ) : Option Nat :=
  match runFor step fuel c with
  | .running _ => none
  | .halted remaining _ => some (fuel - remaining)

/-- Unbounded minimization over steps. Its domain consists of the halting runs. -/
def haltTime (step : σ → Option σ) (c : σ) : Part Nat :=
  Nat.rfind (PFun.lift fun n => (iterate step n c).isNone)

end Dynamics

/-! ## The `k`-counter model -/

/-- One instruction of a `k`-counter machine over control states `Q`. -/
inductive Instruction (Q : Type) (k : Nat) where
  /-- Add one to `counter`, then enter `target`. -/
  | inc (counter : Fin k) (target : Q)
  /-- Branch on `counter`: when it is positive, subtract one and enter `positive`; when
  it is zero, leave it alone and enter `zero`. -/
  | decOrJump (counter : Fin k) (positive zero : Q)
  /-- Stop. -/
  | halt
  deriving DecidableEq, Repr

/-- The counter an instruction reads, and may write. A halt reads none. -/
def Instruction.counter {Q : Type} {k : Nat} : Instruction Q k → Option (Fin k)
  | .inc r _ => some r
  | .decOrJump r _ _ => some r
  | .halt => none

/-- A deterministic finite control over `k` counters: a start state and one instruction
per state. Finiteness of the control is imposed by the choice of `Q`; `Program` below
packages the standard `Fin` presentation, which makes a machine finite data. -/
structure Machine (Q : Type) (k : Nat) where
  /-- The state the machine starts in. -/
  start : Q
  /-- The instruction of each control state. -/
  transition : Q → Instruction Q k

/-- A configuration: the control state and the contents of the `k` counters. -/
structure Config (Q : Type) (k : Nat) where
  /-- The current control state. -/
  state : Q
  /-- The contents of the counters. -/
  counters : Fin k → Nat

namespace Machine

variable {Q : Type} {k : Nat}

/-- Start the machine in its start state on the given counter contents. -/
def initial (m : Machine Q k) (input : Fin k → Nat) : Config Q k := ⟨m.start, input⟩

/-- Execute the instruction of the current state. `none` is the halt. -/
def step (m : Machine Q k) (c : Config Q k) : Option (Config Q k) :=
  match m.transition c.state with
  | .inc r target => some ⟨target, Function.update c.counters r (c.counters r + 1)⟩
  | .decOrJump r positive zero =>
    match c.counters r with
    | 0 => some ⟨zero, c.counters⟩
    | n + 1 => some ⟨positive, Function.update c.counters r n⟩
  | .halt => none

/-- Run at most `fuel` instructions from `c`. -/
def runFor (m : Machine Q k) (fuel : Nat) (c : Config Q k) : Dynamics.Result (Config Q k) :=
  Dynamics.runFor m.step fuel c

/-- The configuration after `n` instructions from `c`, if there are that many. -/
def runFrom (m : Machine Q k) (n : Nat) (c : Config Q k) : Option (Config Q k) :=
  Dynamics.iterate m.step n c

/-- First-halt time of the run from `c`, counting the halt itself. -/
def FirstHaltFrom (m : Machine Q k) (c : Config Q k) (n : Nat) : Prop :=
  Dynamics.FirstHalt m.step c n

/-- The run from `c` reaches `last` and halts there. -/
def HaltsWithFrom (m : Machine Q k) (c last : Config Q k) : Prop :=
  Dynamics.HaltsWith m.step c last

/-- Executable bounded realization of `haltTimeFrom`. -/
def haltWithinFrom (m : Machine Q k) (fuel : Nat) (c : Config Q k) : Option Nat :=
  Dynamics.haltWithin m.step fuel c

/-- Partial first-halt time of the run from `c`. -/
def haltTimeFrom (m : Machine Q k) (c : Config Q k) : Part Nat :=
  Dynamics.haltTime m.step c

/-- The configuration after `n` instructions on `input`, if there are that many. -/
def run (m : Machine Q k) (input : Fin k → Nat) (n : Nat) : Option (Config Q k) :=
  m.runFrom n (m.initial input)

/-- First-halt time on `input`, counting the halt itself. -/
def FirstHalt (m : Machine Q k) (input : Fin k → Nat) (n : Nat) : Prop :=
  m.FirstHaltFrom (m.initial input) n

/-- Executable bounded realization of `haltTime`. -/
def haltWithin (m : Machine Q k) (input : Fin k → Nat) (fuel : Nat) : Option Nat :=
  m.haltWithinFrom fuel (m.initial input)

/-- Partial first-halt time on `input`. -/
def haltTime (m : Machine Q k) (input : Fin k → Nat) : Part Nat :=
  m.haltTimeFrom (m.initial input)

/-- Run `input` with `fuel` instructions and read counter `i` of the halting
configuration. -/
def evalWithin (m : Machine Q k) (fuel : Nat) (i : Fin k) (input : Fin k → Nat) :
    Option Nat :=
  match m.runFor fuel (m.initial input) with
  | .running _ => none
  | .halted _ last => some (last.counters i)

/-- The partial function the machine computes in counter `i`: it halts on `input` with
`output` in that counter. `Thms.computes_unique` shows this is single-valued. -/
def Computes (m : Machine Q k) (i : Fin k) (input : Fin k → Nat) (output : Nat) : Prop :=
  ∃ last, m.HaltsWithFrom (m.initial input) last ∧ last.counters i = output

end Machine

/-- A finite control presented as `Fin (maxState + 1)` states, which makes a `k`-counter
machine finite data. -/
structure Program (k : Nat) where
  /-- The greatest control-state index; the control has `maxState + 1` states. -/
  maxState : Nat
  /-- The machine over that control. -/
  machine : Machine (Fin (maxState + 1)) k

/-- Materialize the finite instruction table in control-state order. -/
def Program.rows {k : Nat} (p : Program k) :
    Vector (Instruction (Fin (p.maxState + 1)) k) (p.maxState + 1) :=
  Vector.ofFn p.machine.transition

end Silmaril.Computability.CounterMachine
