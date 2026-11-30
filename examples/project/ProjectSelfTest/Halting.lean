module

public import Silmaril.Computability.Halting.Examples.Thms
public import Silmaril.Project.Defs

/-! # Halting catalogue rows in the project

The two-successor rows concern separate fuel budgets for one problem. The
negative answer at fuel one refutes only the bounded claim. The URM row,
in contrast, is a refutation of unbounded halting.
-/

namespace ProjectSelfTest.Halting

open Silmaril.Computability.Halting.Examples
open Silmaril.Logic.Halting.Catalogue

@[problem "silmaril.selftest.halting.numeric.zero"
  (title := "Numeric Code zero halts at evaluator fuel one")]
public def numericZeroWithin : Prop := encodedZero.HaltsWithin 1

@[solves "silmaril.selftest.halting.numeric.zero"]
public theorem numericZeroWithin_checked : numericZeroWithin := ⟨encodedZero_witness⟩

@[problem "silmaril.selftest.halting.code.zero"
  (title := "Inductive Code zero halts at evaluator fuel one")]
public def codeZeroWithin : Prop := codeZero.HaltsWithin 1

@[solves "silmaril.selftest.halting.code.zero"]
public theorem codeZeroWithin_checked : codeZeroWithin := ⟨codeZero_witness⟩

@[problem "silmaril.selftest.halting.ski.zero"
  (title := "The SKI observation of translated zero reaches normal form within three contractions")]
public def skiZeroWithin : Prop := skiZero.HaltsWithin 3

@[solves "silmaril.selftest.halting.ski.zero"]
public theorem skiZeroWithin_checked : skiZeroWithin := ⟨skiZero_witness⟩

@[problem "silmaril.selftest.halting.urm.loop" (title := "The URM self-jump halts on empty input")]
public def urmLoopHalts : Prop := loop.Halts

@[refutes "silmaril.selftest.halting.urm.loop"]
public theorem urmLoop_nonhalting : ¬ urmLoopHalts := loop_nonhalting

@[problem "silmaril.selftest.halting.code.two-successors.fuel-one"
  (title := "Two successors at input zero halt at evaluator fuel one")]
public def twoSuccessorsFuelOne : Prop := twoSuccessors.HaltsWithin 1

@[refutes "silmaril.selftest.halting.code.two-successors.fuel-one"]
public theorem twoSuccessorsFuelOne_miss : ¬ twoSuccessorsFuelOne := twoSuccessors_miss

@[problem "silmaril.selftest.halting.code.two-successors.fuel-two"
  (title := "Two successors at input zero halt at evaluator fuel two")]
public def twoSuccessorsFuelTwo : Prop := twoSuccessors.HaltsWithin 2

@[solves "silmaril.selftest.halting.code.two-successors.fuel-two"]
public theorem twoSuccessorsFuelTwo_checked : twoSuccessorsFuelTwo := ⟨twoSuccessors_witness⟩

@[problem "silmaril.selftest.halting.tm.bb2"
  (title := "The two-state machine first halts at attempt six on blank tape")]
public def bb2FirstHalt : Prop := busyBeaverTwo.machine.FirstHalt 6

@[solves "silmaril.selftest.halting.tm.bb2"]
public theorem bb2FirstHalt_checked : bb2FirstHalt := busyBeaverTwo_firstHalt

@[problem "silmaril.selftest.halting.edge.numeric-to-code"
  (title := "Numeric and inductive Code zero agree at every evaluator budget")]
public def numericToCode : Prop := encodedZero.SameBounds codeZero

@[solves "silmaril.selftest.halting.edge.numeric-to-code"]
public theorem numericToCode_checked : numericToCode := encodedZero_sameBounds

@[problem "silmaril.selftest.halting.edge.code-to-ski"
  (title := "Inductive Code zero to SKI has a checked budget translation")]
public def codeToSki : Prop := ∀ n, codeZero.HaltsWithin n → skiZero.HaltsWithin (n + 2)

@[solves "silmaril.selftest.halting.edge.code-to-ski"]
public theorem codeToSki_checked : codeToSki := zeroBound.sound

@[problem "silmaril.selftest.halting.edge.numeric-to-ski"
  (title := "Numeric Code zero to SKI composes the two budget translations")]
public def numericToSki : Prop := ∀ n, encodedZero.HaltsWithin n → skiZero.HaltsWithin (n + 2)

@[solves "silmaril.selftest.halting.edge.numeric-to-ski"]
public theorem numericToSki_checked : numericToSki := encodedZeroBound.sound

end ProjectSelfTest.Halting

silmaril group silmaril.selftest.halting
  (title := "Checked halting examples and cross-format evidence")
  (children := [silmaril.selftest.halting.numeric.zero, silmaril.selftest.halting.code.zero,
    silmaril.selftest.halting.ski.zero, silmaril.selftest.halting.urm.loop,
    "silmaril.selftest.halting.code.two-successors.fuel-one",
    "silmaril.selftest.halting.code.two-successors.fuel-two",
    "silmaril.selftest.halting.edge.numeric-to-code", "silmaril.selftest.halting.edge.code-to-ski",
    "silmaril.selftest.halting.edge.numeric-to-ski", silmaril.selftest.halting.tm.bb2])
