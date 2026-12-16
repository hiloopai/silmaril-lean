module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Thms
public import Silmaril.SSA.MLIR.SCF.For.Thms

/-!
# Walk an unsigned range in a conditional region

Take the arithmetic symbols and evaluator of the existing CF emitter.
This is a while loop, so a zero stride is representable.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Walk

open Silmaril.MLIR
open Silmaril.MLIR.SCF.IfWhile (LoopArm)

abbrev Op := SCF.For.LowerOp (fun _ _ => Empty)

def arith : Pure.Eval Op := SCF.For.lowerEval (fun op _ => op.elim)

def i8 : Arith.Width := ⟨8, by decide⟩
abbrev Inputs := [i8, i8, i8, Pure.i1]
abbrev Outputs := [i8, i8, i8]

/-- Inputs are base, length, stride and enable. Setup computes
`base + length` once. The argument `bound` selects the captured
value from the context [sum, base, length, stride, enable]. -/
def loop (bound : Arith.Var (i8 :: Inputs) i8) : LoopArm Op Inputs [i8, i8] where
  State := [i8]
  Payload := [i8, i8]
  Captures := [i8]
  setup := .letOp (.addi i8) (.cons .here (.cons (.there .here) .nil))
    (.terminator ⟨.cons (.there .here) .nil, .cons bound .nil⟩)
  before :=
    -- Compare the current cursor with the saved bound. Forward the
    -- parent stride below the test, cursor and bound.
    let stride : Arith.Var Inputs i8 := .there (.there .here)
    .letOp (.ult i8) (.cons .here (.cons (.there .here) .nil))
      (.terminator (.condition .here (.cons (.there .here)
        (.cons (SCF.For.weakenVar stride [Pure.i1, i8, i8]) .nil))))
  after := .letOp (.addi i8) (.cons .here (.cons (.there .here) .nil))
    (.terminator (.yield (.cons .here .nil)))
  tail := .terminator (.yield (.cons .here (.cons (.there (.there .here)) .nil)))

/-- Return the final cursor, the saved bound and the parent base.
Disabling the walk skips every operation. -/
def program : SCF.IfWhile.Program Op Inputs Outputs where
  Joined := [i8, i8]
  test := .there (.there (.there .here))
  onTrue := .loop (loop .here)
  onFalse := .straight (.terminator (.yield (.cons .here (.cons .here .nil))))
  cont := .terminator (.ret (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) .nil))))

/-- A type-correct mistake. Capture the base in place of the computed bound. -/
def wrong : SCF.IfWhile.Program Op Inputs Outputs :=
  { program with onTrue := .loop (loop (.there .here)) }

def args (base len stride : BitVec 8) (enabled : Bool) : Arith.Env Inputs :=
  .cons base (.cons len (.cons stride (.cons (BitVec.ofBool enabled) .nil)))

def result (cursor bound base : BitVec 8) : Arith.Env Outputs :=
  .cons cursor (.cons bound (.cons base .nil))

/-- Instrument the same arithmetic with a count of actual primitive
invocations. Administrative closure copies must leave the count alone. -/
def counter : Ordered.Model (Instr Op) :=
  ordered (σ := Nat) (ε := Empty) (fun op xs n => .ok (arith op xs) (n + 1))

abbrev counted := deterministic counter

def event {w} (f : Op [i8, i8] w) (a b : BitVec 8) (n : Nat) : Traces.Event counted :=
  let q := request counted f (.cons a (.cons b .nil)) n
  ⟨q, Traces.respond counter q⟩

/-- With stride two the cursor overshoots the bound. Six calls
include the final failed test. -/
def steps : Traces.Trace counted :=
  [event (.addi i8) 10 3 0, event (.ult i8) 10 13 1,
   event (.addi i8) 10 2 2, event (.ult i8) 12 13 3,
   event (.addi i8) 12 2 4, event (.ult i8) 14 13 5]

def expected : Traces.Observation counted (row Outputs) :=
  .after steps (.returned (.inr (pack counted (result 14 13 10), (6 : Nat))))

def premature : Traces.Observation counted (row Outputs) :=
  .after [event (.addi i8) 10 3 0, event (.ult i8) 10 10 1]
    (.returned (.inr (pack counted (result 10 10 10), (2 : Nat))))

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Walk
