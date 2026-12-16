module

public import Silmaril.Prelude.LibC.Reflection.Defs
public import Silmaril.Prelude.LibC.Linux.Thms
public import Silmaril.Prelude.CReflect.Projection
public import Silmaril.Prelude.PointerMeta.Full

public section
namespace Silmaril.LibC

open CReflect

theorem filePtr_target : PointerDecl.target? FilePtr = some FILE := rfl

theorem Timespec.pointerFree : PointerFree Timespec := inferInstance

theorem Iovec.pointerFields : (PointerMeta.fields Iovec (0 : Fin 1)).direct.map Fin.val = [0] := by
  decide +kernel

theorem Sigval.armKinds :
    (PointerMeta.fields Sigval (0 : Fin 2)).direct.map Fin.val = [] ∧
    (PointerMeta.fields Sigval (1 : Fin 2)).direct.map Fin.val = [0] := by decide +kernel

theorem Msghdr.iovType : (StructLike.fields Msghdr).type Msghdr.field.msg_iov = TypedPtr Iovec :=
  rfl

theorem Msghdr.pointerFields :
    PointerMeta.direct Msghdr (0 : Fin 1) =
      [Msghdr.field.msg_name, Msghdr.field.msg_iov, Msghdr.field.msg_control] := rfl

theorem Mmsghdr.indirectFields :
    PointerMeta.indirect Mmsghdr (0 : Fin 1) = [Mmsghdr.field.msg_hdr] := rfl

theorem Linux.FutexWaitv.pointerFree : PointerFree Linux.FutexWaitv := inferInstance

end Silmaril.LibC
