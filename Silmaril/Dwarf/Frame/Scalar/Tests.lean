module

import Silmaril.Dwarf.Frame.Scalar.Thms
meta import Silmaril.Dwarf.Frame.Scalar.Defs

/-! # Synthetic CFI with all three expression operands -/

namespace Silmaril.Dwarf.Frame.ScalarTests

/-- CFA = r7 + 4. Return column 16 loads at CFA − 4. Column 6 is CFA − 4. -/
def sectionBytes : ByteArray :=
  ⟨#[28, 0, 0, 0, 255, 255, 255, 255, 4, 0, 4, 0, 1, 0x7c, 16,
     0x0f, 2, 0x77, 4, 0x10, 16, 2, 0x34, 0x1c, 0x16, 6, 2, 0x34, 0x1c, 0, 0, 0,
     12, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 8, 0, 0, 0]⟩

def machine : Machine where
  width := .w32
  reg := fun r => if r = 7 then some 996 else none
  load := fun a => if a = 996 then some 44 else none

def sample : Sample := ⟨100, machine, ⟨1000, 44, [(6, 996)]⟩⟩

def failure {ε α : Type} : Except ε α → Option ε
  | .error err => some err
  | .ok _ => none

#guard ((validateFrame .little sectionBytes sample).toOption.bind Except.toOption) == some ()
#guard ((validateFrame .little sectionBytes
  { sample with caller := ⟨1000, 996, []⟩ }).toOption.bind failure) ==
  some (.recovery (.columnMismatch 16 996 44))
#guard ((validateFrame .little sectionBytes
  { sample with machine := { machine with load := fun _ => none } }).toOption.bind failure) ==
  some (.recovery (.missingWord 996))

def evaluate := scalarEvaluator .little machine

-- A dropped missing register is still an eager read. A dereference needs a full word.
#guard failure (evaluate none [0x71, 0, 0x13, 0x30]) == some (.missingRegister 1)
#guard (evaluate (some 996) [0x06]).toOption == some 44
#guard failure (evaluate (some (2^32 - 2)) [0x06]) == some .outOfRange

-- Reject the circular CFA operator, object/CU references, frame base and control flow.
#guard failure (evaluate (some 1000) [0x9c]) == some .unsupportedExpression
#guard [[0x97], [0x98, 0, 0], [0xa1, 0], [0x91, 0], [0x28, 0, 0], []].all fun block =>
  (evaluate (some 1000) block).toOption.isNone

example : scalarEvaluator .big machine none [0x30] = .error .unsupportedExpression := rfl

end Silmaril.Dwarf.Frame.ScalarTests
