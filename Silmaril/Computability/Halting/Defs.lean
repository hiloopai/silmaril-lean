module

public import Silmaril.Logic.Halting.Catalogue.Defs
public import Silmaril.Computability.BusyBeaver.Notation
public import Cslib.Computability.URM.Execution
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Languages.CombinatoryLogic.Evaluation
public import Cslib.Languages.CombinatoryLogic.PartrecToSKI

/-! # Halting catalogue formats for Code, SKI, URM and Busy Beaver notation

Code uses the fuel of Mathlib's evaluator, which also bounds intermediate inputs.
Decoding numeric Code is outside that fuel metric. SKI counts contractions in the
compatible reduction relation and observes a redex-free term. URM counts machine
transitions and observes a program counter at or beyond the end of the program.
Busy Beaver notation counts attempted instructions on the blank tape, including
the final undefined attempt.
-/

@[expose] public section

namespace Silmaril.Computability.Halting

open Silmaril.Logic.Halting.Catalogue (Format Point)
open Nat.Partrec (Code)
open Cslib (SKI)
open scoped Cslib.SKI

def partrec : Format where
  Problem := Code × Nat
  computation :=
    { Witness := fun _ => Nat × Nat
      accepts := fun (code, input) (fuel, output) => code.evaln fuel input = some output }
  cost _ w := w.1

def numericCode : Format :=
  partrec.reduct fun p : Nat × Nat => (Code.ofNatCode p.1, p.2)

def ski : Format where
  Problem := SKI
  computation :=
    { Witness := fun _ => SKI × Nat
      accepts := fun term (result, steps) =>
        Relation.RelatesInSteps SKI.Red term result steps ∧ result.RedexFree }
  cost _ w := w.2

def urm : Format where
  Problem := Cslib.URM.Program × List Nat
  computation :=
    { Witness := fun _ => Cslib.URM.State × Nat
      accepts := fun (program, input) (final, steps) =>
        Relation.RelatesInSteps (Cslib.URM.Step program) (Cslib.URM.State.init input)
          final steps ∧ final.isHalted program }
  cost _ w := w.2

def busyBeaver : Format where
  Problem := BusyBeaver.Program
  computation :=
    { Witness := fun _ => Nat
      accepts := fun program steps => program.machine.FirstHalt steps }
  cost _ := id

inductive Kind
  | partrec
  | numericCode
  | ski
  | urm
  | busyBeaver

def formats : Kind → Format
  | .partrec => partrec
  | .numericCode => numericCode
  | .ski => ski
  | .urm => urm
  | .busyBeaver => busyBeaver

def codePoint (code : Code) (input : Nat) : Point formats := ⟨.partrec, (code, input)⟩

def numericPoint (code input : Nat) : Point formats := ⟨.numericCode, (code, input)⟩

def skiPoint (term : SKI) : Point formats := ⟨.ski, term⟩

def urmPoint (program : Cslib.URM.Program) (input : List Nat) : Point formats :=
  ⟨.urm, (program, input)⟩

def busyBeaverPoint (program : BusyBeaver.Program) : Point formats :=
  ⟨.busyBeaver, program⟩

/-- Apply the translated program to its Church input and observe normalization with
`I` as the iteration function and `K` as its seed. Each Church result reduces to `K`. -/
def codeToSKI (code : Code) (input : Nat) : SKI :=
  code.toSKI ⬝ SKI.toChurch input ⬝ SKI.I ⬝ SKI.K

end Silmaril.Computability.Halting
