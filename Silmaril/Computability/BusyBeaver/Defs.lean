module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.Tape

@[expose] public section

/-!
# Busy Beaver machines and first-halt time

We use the blank-tape and step-count conventions of *Determination of the fifth Busy Beaver
value*, §2 (`bbchallenge-2025-bb5` in `references.bib`). An instruction reads the current cell,
writes, moves one cell left or right, and enters the target state. Attempting an undefined
instruction counts as the final step and leaves the last configuration untouched.
-/

namespace Silmaril.Computability.BusyBeaver

/-- One simultaneous write, move and state change. -/
structure Instruction (Q Γ : Type) where
  write : Γ
  move : Turing.Dir
  target : Q

/-- A deterministic transition table. The default state and symbol give the blank start. -/
structure Machine (Q Γ : Type) where
  transition : Q → Γ → Option (Instruction Q Γ)

/-- A finite machine AST with arbitrary positive state and alphabet dimensions. The maxima
are zero-based indices. -/
structure Program where
  maxState : Nat
  maxSymbol : Nat
  machine : Machine (Fin (maxState + 1)) (Fin (maxSymbol + 1))

/-- Materialize the finite table in state-row and read-symbol order. -/
def Program.rows (p : Program) :
    Vector (Vector (Option (Instruction (Fin (p.maxState + 1)) (Fin (p.maxSymbol + 1))))
      (p.maxSymbol + 1)) (p.maxState + 1) :=
  Vector.ofFn fun q => Vector.ofFn (p.machine.transition q)

/-- The tape is relative to its head. `head` records the absolute cell index. -/
structure Config (Q Γ : Type) [Inhabited Γ] where
  state : Q
  head : Int
  tape : Turing.Tape Γ

/-- An executed prefix either ends at a live configuration or halts with unused fuel and
its last configuration. The halting attempt itself consumes one unit of fuel. -/
inductive RunResult (Q Γ : Type) [Inhabited Γ]
  | running (config : Config Q Γ)
  | halted (remaining : Nat) (last : Config Q Γ)

namespace Machine

variable {Q Γ : Type} [Inhabited Γ]

/-- Start in the default state, at cell zero of an all-blank tape. -/
def initial [Inhabited Q] : Config Q Γ := ⟨default, 0, default⟩

/-- Perform a defined instruction, or signal a halt on an undefined table entry. -/
def step (m : Machine Q Γ) (c : Config Q Γ) : Option (Config Q Γ) :=
  (m.transition c.state c.tape.head).map fun i =>
    let head := match i.move with
      | .left => c.head - 1
      | .right => c.head + 1
    ⟨i.target, head, (c.tape.write i.write).move i.move⟩

/-- Run at most `fuel` attempted instructions. Return as soon as the machine halts. -/
def runFor (m : Machine Q Γ) : Nat → Config Q Γ → RunResult Q Γ
  | 0, c => .running c
  | fuel + 1, c =>
    match m.step c with
    | some next => m.runFor fuel next
    | none => .halted fuel c

/-- The configuration after `n` successful instructions, if there are that many. -/
def runFrom (m : Machine Q Γ) (n : Nat) (c : Config Q Γ) : Option (Config Q Γ) :=
  match m.runFor n c with
  | .running next => some next
  | .halted _ _ => none

/-- The first halt occurs at step `n` exactly when `n - 1` instructions succeeded and the
next instruction is undefined. -/
def FirstHaltFrom (m : Machine Q Γ) (c : Config Q Γ) : Nat → Prop
  | 0 => False
  | n + 1 => ∃ last, m.runFrom n c = some last ∧ m.step last = none

/-- Find the exact first-halt time within `fuel` attempted steps, if any. -/
def haltWithinFrom (m : Machine Q Γ) (fuel : Nat) (c : Config Q Γ) : Option Nat :=
  match m.runFor fuel c with
  | .running _ => none
  | .halted remaining _ => some (fuel - remaining)

/-- Unbounded minimization over attempted steps. Its domain consists of halting runs. -/
def haltTimeFrom (m : Machine Q Γ) (c : Config Q Γ) : Part Nat :=
  Nat.rfind (PFun.lift fun n => (m.runFrom n c).isNone)

/-- Blank-start first-halt predicate, including the final undefined attempt. -/
def FirstHalt [Inhabited Q] (m : Machine Q Γ) (n : Nat) : Prop :=
  m.FirstHaltFrom initial n

/-- Executable bounded realization of `haltTime` from the blank start. -/
def haltWithin [Inhabited Q] (m : Machine Q Γ) (fuel : Nat) : Option Nat :=
  m.haltWithinFrom fuel initial

/-- Partial map from a machine to its first-halt time on the blank tape. -/
def haltTime [Inhabited Q] (m : Machine Q Γ) : Part Nat :=
  m.haltTimeFrom initial

end Machine
end Silmaril.Computability.BusyBeaver
