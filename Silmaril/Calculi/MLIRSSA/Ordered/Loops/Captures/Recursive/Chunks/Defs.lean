module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Thms
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk.Thms

/-! # An inner loop captures a new bound at every outer visit -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks

open Silmaril.MLIR
open Walk (i8 Op)

/-- Base, length, chunk size, stride and enable. -/
abbrev Inputs := [i8, i8, i8, i8, Pure.i1]
abbrev Byte := [i8]
abbrev Outer := scope Byte Byte Inputs
abbrev Inner := scope Byte Byte Outer

def args (base len size stride : BitVec 8) (enabled : Bool) : Arith.Env Inputs :=
  .cons base (.cons len (.cons size (.cons stride (.cons (BitVec.ofBool enabled) .nil))))

def byte (n : BitVec 8) : Arith.Env Byte := .cons n .nil

def yieldAt {Γ : Ctx} (i : Arith.Var Γ i8) : Block Op Γ (.yield Byte) :=
  .done (.yield (.cons i .nil))

def outerSetup : Block Op Inputs (.enter Byte Byte) :=
  .letOp (.addi i8) (.cons .here (.cons (.there .here) .nil))
    (.done ⟨.cons (.there .here) .nil, .cons .here .nil⟩)

/-- Both tests use the current cursor and the nearest saved bound. -/
def test (Γ : Ctx) : Block Op (scope Byte Byte Γ) (.condition Byte) :=
  .letOp (.ult i8) (.cons .here (.cons (.there .here) .nil))
    (.done (.condition .here (.cons (.there .here) .nil)))

/-- Capture min(cursor + size, outer bound). The alternative under
test mistakenly uses the outer bound in both arms. -/
def innerSetup (useOuter : Bool) : Block Op Outer (.enter Byte Byte) :=
  let size : Arith.Var Inputs i8 := .there (.there .here)
  .letOp (.addi i8) (.cons .here (.cons (SCF.For.weakenVar size [i8, i8]) .nil)) <|
  .letOp (.ult i8) (.cons .here (.cons (.there (.there .here)) .nil)) <|
    -- [test, sum, cursor, outer bound, inputs...]
    let bound : Arith.Var (Pure.i1 :: i8 :: Outer) i8 := .there (.there (.there .here))
    .letIf .here (yieldAt (if useOuter then bound else .there .here)) (yieldAt bound)
      (.done ⟨.cons (.there (.there (.there .here))) .nil, .cons .here .nil⟩)

/-- Read the parent stride below both pairs of cursor and bound. -/
def advance : Block Op Inner (.yield Byte) :=
  let stride : Arith.Var Inputs i8 := .there (.there (.there .here))
  .letOp (.addi i8) (.cons .here (.cons (SCF.For.weakenVar stride [i8, i8, i8, i8]) .nil))
    (yieldAt .here)

def chunk (useOuter : Bool) : Block Op Outer (.yield Byte) :=
  .letWhile (innerSetup useOuter) (test Outer) advance (yieldAt .here)

def walk (useOuter : Bool) : Block Op Inputs (.yield Byte) :=
  .letIf (.there (.there (.there (.there .here))))
    (.letWhile outerSetup (test Inputs) (chunk useOuter) (yieldAt .here))
    (yieldAt .here) (yieldAt .here)

abbrev program := walk false
abbrev wrong := walk true
abbrev model := total Walk.arith

def exampleInput := args 10 3 2 1 true

def event {w} (f : Op [i8, i8] w) (a b : BitVec 8) : Traces.Event model :=
  let q := request model f (.cons a (.cons b .nil)) ()
  ⟨q, Traces.respond (pureOps Walk.arith) q⟩

def add := event (.addi i8)
def lt := event (.ult i8)

/-- Two chunks. The last attempted bound 14 is clamped to 13. -/
def visits : Traces.Trace model :=
  [add 10 3, lt 10 13,
   add 10 2, lt 12 13, lt 10 12, add 10 1, lt 11 12, add 11 1, lt 12 12, lt 12 13,
   add 12 2, lt 14 13, lt 12 13, add 12 1, lt 13 13, lt 13 13]

/-- The misbound inner loop consumes the whole range on its first visit. -/
def singleVisit : Traces.Trace model :=
  [add 10 3, lt 10 13,
   add 10 2, lt 12 13, lt 10 13, add 10 1, lt 11 13, add 11 1, lt 12 13, add 12 1, lt 13 13, lt 13 13]

def observed (useOuter : Bool) : Traces.Observation model (row Byte) :=
  .after (if useOuter then singleVisit else visits) (.returned (answer Walk.arith (byte 13)))

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks
