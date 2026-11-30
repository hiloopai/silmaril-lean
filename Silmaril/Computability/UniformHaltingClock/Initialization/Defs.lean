module

public import Silmaril.Computability.UniformHaltingClock.FuelSimulation.Thms
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! A finite TM2 preparation phase followed by an existing program. -/

@[expose] public section

namespace Silmaril.Computability.UniformHaltingClock.Initialization

/-- The extra stack at `none` is private to preparation. -/
def Alphabet (body : Program) (Scratch : Type) : Option body.tm.K → Type
  | none => Scratch
  | some k => body.tm.Γ k

/-- Preparation can use extra scratch symbols, memory, and labels. The body
starts when control transfers to one of the original labels. -/
structure Setup (body : Program) where
  Scratch : Type
  scratchFinite : Fintype Scratch
  Memory : Type
  memoryFinite : Fintype Memory
  initialMemory : Memory
  Phase : Type
  phaseFinite : Fintype Phase
  entry : Phase
  statement : Phase →
    Turing.TM2.Stmt (Alphabet body Scratch) (Phase ⊕ body.tm.Λ) (body.tm.σ × Memory)

namespace Setup

variable {body : Program} (setup : Setup body)

/-- Embed the body stacks and the independent preparation stack. -/
def withScratch (contents : ∀ k, List (body.tm.Γ k)) (scratch : List setup.Scratch) :
    ∀ k, List (Alphabet body setup.Scratch k) :=
  Option.rec (motive := fun k => List (Alphabet body setup.Scratch k)) scratch contents

/-- Body statements use only body stacks, control, and labels. -/
def liftStmt : Turing.TM2.Stmt body.tm.Γ body.tm.Λ body.tm.σ →
    Turing.TM2.Stmt (Alphabet body setup.Scratch) (setup.Phase ⊕ body.tm.Λ) (body.tm.σ × setup.Memory)
  | .push k f q => .push (some k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (some k) (fun v x => (f v.1 x, v.2)) (liftStmt q)
  | .pop k f q => .pop (some k) (fun v x => (f v.1 x, v.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt q)
  | .branch test yes no => .branch (fun v => test v.1) (liftStmt yes) (liftStmt no)
  | .goto f => .goto (fun v => .inr (f v.1))
  | .halt => .halt

/-- Prefix the preparation phase to the body code. -/
def program : Program :=
  letI := body.tm.kDecidableEq
  letI := body.tm.kFin
  letI := body.tm.ΛFin
  letI := body.tm.σFin
  letI := setup.phaseFinite
  letI := setup.memoryFinite
  { tm := {
      K := Option body.tm.K
      k₀ := some body.tm.k₀
      k₁ := some body.tm.k₁
      Γ := Alphabet body setup.Scratch
      Λ := setup.Phase ⊕ body.tm.Λ
      main := .inl setup.entry
      σ := body.tm.σ × setup.Memory
      initialState := (body.tm.initialState, setup.initialMemory)
      Γk₀Fin := body.tm.Γk₀Fin
      m := fun
        | .inl phase => setup.statement phase
        | .inr label => Setup.liftStmt setup (body.tm.m label) }
    finiteAlphabet := fun
      | none => setup.scratchFinite
      | some k => body.finiteAlphabet k
    inputSymbol := body.inputSymbol
    answer := fun v => body.answer v.1 }

/-- Embed a body configuration with the given preparation state. -/
def embed (bodyCfg : body.tm.Cfg) (memory : setup.Memory) (scratch : List setup.Scratch) :
    setup.program.tm.Cfg :=
  ⟨bodyCfg.l.map Sum.inr, (bodyCfg.var, memory), Setup.withScratch setup bodyCfg.stk scratch⟩

end Setup

/-- Besides its transition bound, preparation must establish the simulator's
full initializer contract for the encoded input and its assigned deadline. -/
def Setup.Prepares {source : Program} (setup : Setup (FuelSimulation.program source))
    (encoding : InputEncoding) (budget time : Nat → Nat) : Prop :=
  ∀ n, ∃ steps ready memory scratch,
    setup.program.Path steps ((setup.program.machine encoding).initial n)
      (Setup.embed setup ready memory scratch) ∧
    FuelSimulation.Initialized source ((source.machine encoding).initial n)
      (budget (encoding.size n)) ready ∧ steps ≤ time (encoding.size n)

/-- The linear deadline is one tick per input symbol plus one extra tick. -/
def linearClock : PolynomialClock := ⟨1, Nat.one_pos, 1⟩

/-- Move the input to scratch while counting, then move it back. -/
def linearSetup (source : Program) : Setup (FuelSimulation.program source) where
  Scratch := source.tm.Γ source.tm.k₀
  scratchFinite := source.finiteAlphabet source.tm.k₀
  Memory := Option (source.tm.Γ source.tm.k₀)
  memoryFinite := letI := source.finiteAlphabet source.tm.k₀; inferInstance
  initialMemory := none
  Phase := Bool
  phaseFinite := inferInstance
  entry := false
  statement :=
    let read := fun state symbol => (state.1, symbol)
    let present := fun state => state.2.isSome
    let symbol := fun state => state.2.getD (source.inputSymbol false)
    let input := some (some source.tm.k₀)
    fun
    | false =>
      .pop input read (.push (some none) (fun _ => ())
        (.branch present (.push none symbol (.goto fun _ => .inl false)) (.goto fun _ => .inl true)))
    | true =>
      .pop none read
        (.branch present (.push input symbol (.goto fun _ => .inl true)) (.goto fun _ => .inr source.tm.main))

end Silmaril.Computability.UniformHaltingClock.Initialization
