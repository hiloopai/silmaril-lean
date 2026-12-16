module

import Silmaril.Dwarf.Frame.Thms

/-! # Synthetic prologue, epilogue and a branch back to body rules -/

namespace Silmaril.Dwarf.Frame.Examples

def cie : Cie :=
  ⟨.w64, 2, -8, 16, [.cfa (.base 7 8), .column 16 (.offset (-8)), .column 6 .sameValue]⟩

def fde : Fde :=
  ⟨cie, 100, 8, [
    .advance 1, .edit (.cfaOffset 16), .edit (.column 6 (.offset (-16))),
    .rememberState, .setLoc 104, .edit (.cfaOffset 8), .restore 6,
    .advance 1, .restoreState]⟩

def machine (sp fp : Nat) : Machine where
  width := .w64
  reg := fun r => if r = 7 then some sp else if r = 6 then some fp else none
  load := fun a => if a = 992 then some 42 else if a = 984 then some 2000 else none

def caller : Snapshot := ⟨1000, 42, [(6, 2000)]⟩

def check (pc : Nat) (m : Machine) (s : Snapshot := caller) :=
  fde.compile.map fun table => validateAt table pc m s

example : check 101 (machine 992 2000) = .ok (.ok ()) := rfl
example : check 102 (machine 984 123) = .ok (.ok ()) := rfl
example : check 104 (machine 992 2000) = .ok (.ok ()) := rfl
example : check 106 (machine 984 123) = .ok (.ok ()) := rfl
example : check 108 (machine 984 123) = .ok (.error .uncovered) := rfl

example : check 102 (machine 992 2000) =
    .ok (.error (.recovery (.cfaMismatch 1000 1008))) := rfl
example : check 102 (machine 984 123) { caller with returnAddress := 43 } =
    .ok (.error (.recovery (.columnMismatch 16 43 42))) := rfl
example : check 102 { machine 984 123 with load := fun _ => none } =
    .ok (.error (.recovery (.missingWord 992))) := rfl
example : check 102 { machine 984 123 with width := .w32 } =
    .ok (.error .widthMismatch) := rfl
example : (fde.compile.map fun rs => validateAt (rs ++ rs) 102 (machine 984 123) caller) =
    .ok (.error .ambiguous) := rfl

def status (ops : List Instr) := ({ fde with program := ops }.compile).map List.length

example : status [.restoreState] = .error .stackUnderflow := rfl
example : status [.setLoc 100] = .error (.invalidLocation 100 100) := rfl
example : status [.advance 5] = .error (.invalidLocation 100 110) := rfl
example : status [.advance 0, .setLoc 108] = .ok 1 := rfl
example : status [.edit (.cfa (.expression [])), .edit (.cfaRegister 2)] =
    .error .expectedBase := rfl

def recover (rule : Rule) := rule.recover (machine 984 123) 1000 16

example : recover (.valOffset (-8)) = .ok 992 := rfl
example : recover (.register 6) = .ok 123 := rfl
example : recover .undefined = .error (.undefinedColumn 16) := rfl
example : recover .sameValue = .error (.missingRegister 16) := rfl
example : recover (.offset (-1001)) = .error .outOfRange := rfl
example : recover (.expression [0x9c]) = .error .unsupportedExpression := rfl
example : (machine 0 0).readWord (2^64 - 7) = .error .outOfRange := rfl

/-- A client can turn a concrete comparison into a proof about independent inputs. -/
example : Agrees { cfa := .base 7 8, reg := fun _ => .offset (-8) } 16
    (machine 992 0) ⟨1000, 42, []⟩ :=
  (validate_iff _ _ _ _ _).mp rfl

/-- Compilation and a successful comparison witness truth of the original IR. -/
theorem body_correct : fde.CorrectAt 102 (machine 984 123) caller := by
  let rs := fde.compile.toOption.get (by rfl)
  exact (fde.validateAt_iff rs rfl _ _ _ _).mp rfl

def samples : List Sample :=
  [⟨101, machine 992 2000, caller⟩, ⟨102, machine 984 123, caller⟩]

example : (fde.compile.map (fun rs => validateSamples rs samples)) = .ok (.ok ()) := rfl
example : validateSamples [] [] = .error .empty := rfl
example : (fde.compile.map fun rs =>
    validateSamples rs (samples ++ [⟨108, machine 992 2000, caller⟩])) =
    .ok (.error (.failed 108 .uncovered)) := rfl

end Silmaril.Dwarf.Frame.Examples
