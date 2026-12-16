module

import Silmaril.Prelude.LibC.Reflection.Thms

namespace Silmaril.LibC

open ScalarABI (CScalar Target)
open Linux CReflect

example : (shapeOf Timespec).variants.count = 1 := rfl
example : (StructLike.fields Timespec).type (0 : Fin 2) = TimeT := rfl
example : (StructLike.fields Itimerspec).type (1 : Fin 2) = Timespec := rfl
example : (shapeOf Sigval).variants.count = 2 := rfl
example : (shapeOf Sigval).variants.type (1 : Fin 2) = VoidPtr := rfl
example : ((bindingOf Sigval).field (1 : Fin 2) (0 : Fin 1)).offset = 0 := by decide +kernel
example : (bindingOf Sigval).flatten.layout = layoutOf Sigval := by decide +kernel
example : (PointerMeta.directPaths Sigval).map (PointerMeta.Path.ordinal Sigval) = [(1, 0)] :=
  by decide +kernel
example : ¬ PointerFree Sigval := by decide +kernel
example : pointerInfo Sigval = .indirect := by decide +kernel
example : (PointerMeta.ArmInfo.child (T := Sigval) (0 : Fin 2)).info = .free := rfl
example : (PointerMeta.ArmInfo.child (T := Sigval) (1 : Fin 2)).info = .direct := rfl
example : PointerMeta.Full Sigval CScalar := inferInstance
example : PointerFree Pollfd := by decide +kernel
example : PointerFree IntptrT := inferInstance
example : pointerInfo FilePtr = .direct := rfl
example : PointerDecl.nullable? FilePtr = none := rfl
example : PointerDecl.target? (TypedPtr Iovec) = some Iovec := rfl
example : PointerDecl.nullable? (TypedPtr Iovec) = some true := rfl
example : PointerDefault (TypedPtr Iovec) := inferInstance
example : PointerIn Target.i386SysV (TypedPtr Iovec UInt32) := inferInstance
example : ¬ PointerIn Target.i386SysV (TypedPtr Iovec) := by
  intro h
  have : 8 = 4 := h.width_eq
  contradiction

example : (PointerMeta.Child.evidence (U := FILE)).info = .unknown := rfl
example : True := by
  fail_if_success have := (inferInstance : HasShape FILE)
  fail_if_success have := (inferInstance : PointerFree FILE)
  fail_if_success have := (inferInstance : HasLayout Void)
  fail_if_success have := (inferInstance : PointerDecl SocketFD)
  fail_if_success have := (inferInstance : PointerDecl UInt64)
  fail_if_success have := (inferInstance : PointerIn Target.i386SysV (TypedPtr Iovec))
  trivial

example : PointerFree SocketFD := inferInstance
example : PointerFree SockaddrIn := inferInstance
example : ¬ PointerFree Mmsghdr := by decide +kernel
example : PointerMeta.either FutexWaitv (0 : Fin 1) = [] := rfl
example : PointerMeta.unknown FutexWaitv (0 : Fin 1) = [] := rfl
example : (layoutOf FutexWaitv).toPair = (24, 8) := by decide +kernel
example : (layoutIn Target.i386SysV FutexWaitv).toPair = (24, 4) := by decide +kernel
example : (layoutOf Msghdr).toPair = (56, 8) := by decide +kernel
example : (layoutOf Mmsghdr).toPair = (64, 8) := by decide +kernel
example : (layoutIn Target.i386SysV Msghdr).toPair = (28, 4) := by decide +kernel
example : ((treeOf KernelItimerspec).leafAt? [1, 1]).map (·.offset) = some 24 := by decide +kernel
example : ((treeOf SockaddrIn).leafAt? [2, 0]).map (·.offset) = some 4 := by decide +kernel
example : ((treeOf SockaddrIn).leafAt? [3, 8]).isNone := by decide +kernel

example (f : FutexWaitv) : (FutexWaitv.reflectedFields FutexWaitv.field.uaddr).get f = f.uaddr := rfl
example : (StructLike.fields FutexWaitv).type FutexWaitv.field.uaddr = UInt64 := rfl
example : (StructLike.fields Mmsghdr).type Mmsghdr.field.msg_hdr = Msghdr := rfl
example : ((bindingIn Target.i386SysV Msghdr).field (0 : Fin 1) Msghdr.field.msg_iov).offset =
    8 := by decide +kernel

@[c_struct packed]
structure Batch where
  tag : UInt8
  messages : Vector Mmsghdr 2
  notify : Sigval

example : (layoutOf Batch).toPair = (137, 1) := by decide +kernel
example : ((treeOf Batch).leafAt? [1, 1, 0, 2]).map (·.offset) = some 81 := by decide +kernel
example : (PointerMeta.fields Batch (0 : Fin 1)).either.map Fin.val = [1, 2] := by decide +kernel
example : CTypeLike Batch CScalar := inferInstance
example : PointerMeta.Full Batch CScalar := inferInstance

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

example : PointerMeta.FullIn abi Timespec CScalar := inferInstance
example : PointerMeta.FullIn abi Timeval CScalar := inferInstance
example : PointerMeta.FullIn abi Itimerspec CScalar := inferInstance
example : PointerMeta.FullIn abi Itimerval CScalar := inferInstance
example : PointerMeta.FullIn abi Iovec CScalar := inferInstance
example : PointerMeta.FullIn abi Pollfd CScalar := inferInstance
example : PointerMeta.FullIn abi Sigval CScalar := inferInstance
example : PointerMeta.FullIn abi InAddr CScalar := inferInstance
example : PointerMeta.FullIn abi Sockaddr CScalar := inferInstance
example : PointerMeta.FullIn abi SockaddrIn CScalar := inferInstance
example : PointerMeta.FullIn abi Msghdr CScalar := inferInstance
example : PointerMeta.FullIn abi Mmsghdr CScalar := inferInstance
example : PointerMeta.FullIn abi KernelTimespec CScalar := inferInstance
example : PointerMeta.FullIn abi KernelItimerspec CScalar := inferInstance
example : PointerMeta.FullIn abi FutexWaitv CScalar := inferInstance

section FalseArm
local instance : PointerMeta.ArmInfo Sigval := ⟨fun _ => some ⟨.free⟩⟩
example : ¬ PointerMeta.Full Sigval CScalar := by decide +kernel
example : ¬ PointerMeta.FullIn abi Sigval CScalar := of_decide_eq_false rfl
end FalseArm

section FalseFields
local instance : PointerMeta.Children Sigval := ⟨fun _ _ => ⟨.free⟩, .payloads⟩
example : PointerMeta.eitherPaths Sigval = [] := rfl
example : ¬ PointerMeta.NominalFree Sigval := fun h => by cases h (1 : Fin 2)
example : ¬ PointerMeta.FullIn abi Sigval CScalar := of_decide_eq_false rfl
example : pointerInfo (Vector Sigval 2) = .indirect := rfl
example : PointerMeta.indirect Batch (0 : Fin 1) = [Batch.field.messages, Batch.field.notify] :=
  rfl
end FalseFields

end Silmaril.LibC
