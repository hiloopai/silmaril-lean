module

public import Silmaril.Prelude.ByteStruct.Derive
public import Silmaril.Machine.VirtualAddress.Pointer.TypedRepresentation
meta import Silmaril.Prelude.ByteStruct.Derive
meta import Silmaril.Machine.VirtualAddress.Pointer.TypedRepresentation

/-! Typed pointer slots in C records and fixed-width virtual word restrictions. -/

@[expose] public section
namespace Silmaril.Machine.VirtualAddress.TypedExamples
open ScalarABI
open ByteStruct (decode?)
open Blob (bytes)

inductive Handle

abbrev Link := TypedPtr Handle
abbrev HighLink := TypedPtr Handle HPtr57Interior?
abbrev LiveLink := TypedPtr Handle (NonNull VPtr48?)

example : PointerDecl.target? VPtr48? = none := rfl
example : PointerDecl.nullable? LiveLink = some false := rfl
example : PointerDecl.target? LiveLink = some Handle := rfl
example : PointerDecl.nullable? HighLink = some true := rfl
example : PointerDefault LiveLink := inferInstance
example : PointerDefault VPtr48 := inferInstance
example : PointerDefault (TypedPtr Handle Virt48) := inferInstance
example : PointerIn Target.win64 (NonNull HighLink) := inferInstance
example : IsPacked LiveLink := inferInstance
example : LayoutRep.Selector (layoutRepIn Target.i386SysV (TypedPtr Handle UInt32)) := inferInstance

example : (treeOf VPtr48).ty = .leaf .unsignedLongLong := rfl
example : (treeOf LiveLink).ty = .leaf .pointer := rfl
example : (layoutIn Target.i386SysV VPtr48).toPair = (8, 4) := rfl
example : (layoutIn Target.i386SysV LiveLink).toPair = (4, 4) := rfl
example : ¬PointerIn Target.i386SysV VPtr48 := Ptr.not_i386
example : ¬ByteStruct.CWidth Target.i386SysV LiveLink :=
  fun h => (by decide : 8 ≠ 4) h.width_eq

example : True := by
  fail_if_success have : Pointer Virt48 := inferInstance
  fail_if_success have : PointerTo VPtr48 := inferInstance
  fail_if_success have : HasLayoutRepIn Target.i386SysV Link := inferInstance
  fail_if_success have : ByteStruct.Alignment Target.i386SysV Link := inferInstance
  fail_if_success have : HasLayoutRep (TypedPtr Handle UInt32) := inferInstance
  trivial

def paddedSlot : ABI.LayoutFn CScalar :=
  ⟨fun id => (8, if id = .pointer then 8 else 4), fun _ => by split <;> decide⟩

instance : PointerWidth paddedSlot UInt64 := ⟨rfl⟩
example : PointerIn paddedSlot LiveLink := inferInstance
example : ¬PointerIn paddedSlot VPtr48 :=
  fun h => (by decide : 4 ≠ 8) (congrArg (·.align) h.layout_eq)

@[c_struct]
structure Request (P : Type) where
  status : UInt32
  handle : P

@[c_struct layout=Target.i386SysV]
structure Request32 (P : Type) where
  status : UInt32
  handle : P

#guard (Request.byteLayout (P := NonNull Link)).width == 16
#guard (Request.byteLayout (P := LiveLink)).width == 16
#guard (Request32.byteLayout (P := TypedPtr Handle UInt32)).width == 8
#check_failure Request32.byteLayout (P := Link)
#check_failure Request.byteLayout (P := TypedPtr Handle UInt32)

#guard bytes (⟨0x1122334455667788⟩ : Link) == [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11].toByteArray
#guard Pointer.address (Null.null : HighLink) == 0
#guard (decode? HighLink (bytes (0 : UInt64))).isSome
#guard (decode? (NonNull HighLink) (bytes (0 : UInt64))).isNone
#guard (decode? HighLink (bytes (-1 : UInt64))).isNone
#guard (decode? LiveLink (bytes (0x0000800000000000 : UInt64))).isNone
#guard (decode? LiveLink (bytes (0xffff800000000000 : UInt64))).isSome
#guard (decode? Link (bytes (1 : UInt32))).isNone

end Silmaril.Machine.VirtualAddress.TypedExamples
