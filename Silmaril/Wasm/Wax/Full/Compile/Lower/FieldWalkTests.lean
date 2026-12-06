module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms

/-! # Tests of the field walkers

Kernel-checked (`rfl`) evaluations of the structural `fieldInstrs` and `fieldTypeRefs`:
the lowered function field of the condition-free singleton module (`fn f_0: t_0() -> i32`,
exported as `run`, body `i32.const 7`) and its type field, and nested `moduleIf`s, where
the walkers keep syntax order (then-fields before else-fields, outer before later). -/

namespace Silmaril.Wasm.Wax.Full.Lower.FieldWalkTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

def c7 : TInstr := .const (.i32 "7")

/-- The singleton's lowered function field. -/
def runField : Text.ModuleField :=
  .func (some "f_0") (some (.id "t_0"), some ⟨#[], #[.i32]⟩) [] [c7] ["run"] none

/-- Kernel smoke tests on the singleton's lowered fields. -/
example : fieldInstrs runField = [c7] := rfl
example : fieldTypeRefs runField = ["t_0"] := rfl
example : fieldInstrs (.types #[]) = [] := rfl
example : fieldTypeRefs (.types #[]) = [] := rfl

def g (n : String) (i : TInstr) : Text.ModuleField :=
  .global (some n) ⟨false, .ref ⟨true, .type (.id n)⟩⟩ [i] []

/-- `g a; if { g b; if { g c } else { g d } } else { g e }; g f` as one `moduleIf` tree. -/
def tree : Text.ModuleField :=
  .moduleIf (.var "x")
    [g "b" .nop, .moduleIf (.var "y") [g "c" .drop] (some [g "d" .unreachable])]
    (some [g "e" .return])

/-- Then-fields before else-fields, nested in place (kernel-checked). -/
example : fieldInstrs tree = [.nop, .drop, .unreachable, .return] := rfl
example : fieldTypeRefs tree = ["b", "c", "d", "e"] := rfl
example : [g "a" .nop, tree, g "f" .drop].flatMap fieldTypeRefs = ["a", "b", "c", "d", "e", "f"] :=
  rfl

end Silmaril.Wasm.Wax.Full.Lower.FieldWalkTests
