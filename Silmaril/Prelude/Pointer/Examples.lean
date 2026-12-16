module

import Silmaril.Prelude.Pointer.Thms

/-! Codec-free shape and nullability checks, including incomplete declarations. -/

namespace Silmaril.Pointer.Examples
open ScalarABI

inductive Connection
inductive Callback

instance : PointerDecl Callback := ⟨some (TypedPtr Connection → Int32), none⟩

example : PointerDecl.nullable? Callback = none := rfl
example : PointerDecl.target? (TypedPtr Connection) = some Connection := rfl
example : PointerDecl.nullable? (TypedPtr Connection) = some true := rfl
example : PointerDecl.target? (NonNull (TypedPtr Connection)) = some Connection := rfl
example : PointerDecl.nullable? (NonNull (TypedPtr Connection)) = some false := rfl
example : Pointer.address (Null.null : TypedPtr Connection) = 0 := rfl

example : True := by
  fail_if_success have : Pointer UInt64 := inferInstance
  fail_if_success have : PointerDecl UInt64 := inferInstance
  fail_if_success have : Pointer Callback := inferInstance
  fail_if_success have : Null Callback := inferInstance
  fail_if_success have : Null (NonNull (TypedPtr Connection)) := inferInstance
  trivial

example : PointerDefault (NonNull (TypedPtr Connection)) := inferInstance
example : PointerIn Target.win64 (TypedPtr Connection) := inferInstance
example : PointerIn Target.i386SysV (TypedPtr Connection UInt32) := inferInstance
example : (treeOf (TypedPtr Connection)).ty = .leaf .pointer := rfl

example : ¬PointerIn Target.i386SysV (TypedPtr Connection) := by
  fail_if_success have : PointerIn Target.i386SysV (TypedPtr Connection) := inferInstance
  exact fun h => (by decide : 8 ≠ 4) h.width_eq

example : ¬PointerDefault (TypedPtr Connection UInt32) :=
  fun h => (by decide : 4 ≠ 8) h.width_eq

section
local instance : Null (TypedPtr Connection) := ⟨⟨1⟩⟩

example : ¬LawfulNull (TypedPtr Connection) := by
  fail_if_success have : Pointer (NonNull (TypedPtr Connection)) := inferInstance
  exact fun h => (by decide : 1 ≠ 0) h.zero
end

end Silmaril.Pointer.Examples
