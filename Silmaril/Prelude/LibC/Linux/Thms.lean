module

public import Silmaril.Prelude.LibC.Linux.Defs

public section
namespace Silmaril.LibC

theorem socketFD_rank : CLayout.HasType.ty SocketFD = .leaf .int := rfl

namespace Linux

theorem FutexWaitv.uaddr_rank :
    FutexWaitv.record.members FutexWaitv.field.uaddr = .leaf .unsignedLongLong := rfl

theorem KernelTimespec.lp64 : layoutOf KernelTimespec = layoutOf Timespec := by decide +kernel

theorem KernelTimespec.i386 :
    layoutIn ScalarABI.Target.i386SysV KernelTimespec ≠ layoutIn ScalarABI.Target.i386SysV Timespec :=
  by decide +kernel

end Linux
end Silmaril.LibC
