module

public import Silmaril.Computability.UniformHaltingClock.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A fuel-fed bounded simulator for fixed TM2 code. -/

@[expose] public section

namespace Silmaril.Computability.UniformHaltingClock.FuelSimulation

/-- The extra stack at `none` has a one-symbol alphabet. -/
def Alphabet (source : Program) : Option source.tm.K → Type
  | none => Unit
  | some k => source.tm.Γ k

/-- The flag is set during a simulated source transition and cleared on timeout. -/
abbrev Control (source : Program) := source.tm.σ × Bool

/-- A terminal source result includes its Boolean answer. Timeout gives `none`. -/
def result (source : Program) (state : Control source) : Option Bool :=
  if state.2 then some (source.answer state.1) else none

/-- Embed the source stacks and give the simulator the supplied unary tally. -/
def withFuel (source : Program) (contents : ∀ k, List (source.tm.Γ k)) (ticks : List Unit) :
    ∀ k, List (Alphabet source k) :=
  Option.rec (motive := fun k => List (Alphabet source k)) ticks contents

/-- Lift a source statement without touching fuel or the flag. -/
def liftStmt (source : Program) : Turing.TM2.Stmt source.tm.Γ source.tm.Λ source.tm.σ →
    Turing.TM2.Stmt (Alphabet source) source.tm.Λ (Control source)
  | .push k f next => .push (some k) (fun s => f s.1) (liftStmt source next)
  | .peek k f next => .peek (some k) (fun s a => (f s.1 a, s.2)) (liftStmt source next)
  | .pop k f next => .pop (some k) (fun s a => (f s.1 a, s.2)) (liftStmt source next)
  | .load f next => .load (fun s => (f s.1, s.2)) (liftStmt source next)
  | .branch test yes no => .branch (fun s => test s.1) (liftStmt source yes) (liftStmt source no)
  | .goto f => .goto fun s => f s.1
  | .halt => .halt

/-- At a live label, spend one tick and execute its source statement in a
single TM2 transition. Empty fuel at a live label produces a timeout halt. -/
def guardedStmt (source : Program) (label : source.tm.Λ) :
    Turing.TM2.Stmt (Alphabet source) source.tm.Λ (Control source) :=
  .peek none (fun s tick => (s.1, tick.isSome))
    (.branch Prod.snd (.pop none (fun s _ => s) (liftStmt source (source.tm.m label))) .halt)

/-- The Boolean answer of the compiled program reports whether the source
halted within the deadline. `result` additionally reads the source's answer. -/
def program (source : Program) : Program :=
  letI := source.tm.kDecidableEq
  letI := source.tm.kFin
  letI := source.tm.σFin
  { tm := {
      K := Option source.tm.K
      k₀ := some source.tm.k₀
      k₁ := some source.tm.k₁
      Γ := Alphabet source
      Λ := source.tm.Λ
      main := source.tm.main
      ΛFin := source.tm.ΛFin
      σ := Control source
      initialState := (source.tm.initialState, true)
      Γk₀Fin := source.tm.Γk₀Fin
      m := guardedStmt source }
    finiteAlphabet := fun
      | none => inferInstanceAs (Fintype Unit)
      | some k => source.finiteAlphabet k
    inputSymbol := source.inputSymbol
    answer := Prod.snd }

/-- An embedded terminal source is already a terminal simulator configuration. -/
def embed (source : Program) (cfg : source.tm.Cfg) (ticks : List Unit) : (program source).tm.Cfg :=
  ⟨cfg.l, (cfg.var, true), withFuel source cfg.stk ticks⟩

/-- A separate initializer must establish these fields at the simulation entry.
The simulator counts transitions starting at `ready`. -/
structure Initialized (source : Program) (start : source.tm.Cfg) (fuel : Nat)
    (ready : (program source).tm.Cfg) : Prop where
  label : ready.l = start.l
  control : ready.var = (start.var, true)
  sourceStacks : ∀ k, ready.stk (some k) = start.stk k
  fuelLength : (ready.stk none).length = fuel

/-- Configuration-level use of the measured family's inclusive reference test. -/
def reference (source : Program) : StepMachine source.tm.Cfg source.tm.Cfg where
  initial := id
  step := source.tm.step

/-- The measured reference gives the exact first-halt count and the source's
terminal control gives its answer. On timeout, the source is still live after
`fuel` steps and the simulator halts in one extra step. -/
def Matches (source : Program) (start : source.tm.Cfg) (fuel steps : Nat) : Option Bool → Prop
  | none => (reference source).firstHaltWithin? start fuel = none ∧ steps = fuel + 1 ∧
      ∃ live next, source.Path fuel start live ∧ source.tm.step live = some next
  | some answer => (reference source).firstHaltWithin? start fuel = some steps ∧
      ∃ final, source.Path steps start final ∧ source.tm.step final = none ∧ source.answer final.var = answer

end Silmaril.Computability.UniformHaltingClock.FuelSimulation
