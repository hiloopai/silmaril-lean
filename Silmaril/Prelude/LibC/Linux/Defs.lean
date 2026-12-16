module

public import Silmaril.Prelude.LibC.Defs
public import Silmaril.Prelude.ByteStruct.Derive

/-! # Object declarations from glibc and Linux UAPI headers on x86-64 Linux -/

@[expose] public section
namespace Silmaril.LibC

/-- Linux socket calls take and return C int file descriptors. -/
abbrev SocketFD := Int32

abbrev SaFamilyT := UInt16
abbrev InPortT := UInt16
abbrev InAddrT := UInt32

/-- Plain C char keeps its own rank even when its carrier is a byte. -/
abbrev CChar := CLayout.Ranked .char UInt8

@[c_struct]
structure InAddr where
  s_addr : InAddrT

@[c_struct]
structure Sockaddr where
  sa_family : SaFamilyT
  sa_data : Vector CChar 14

@[c_struct]
structure SockaddrIn where
  sin_family : SaFamilyT
  sin_port : InPortT
  sin_addr : InAddr
  sin_zero : Vector UInt8 8

namespace Linux

/-- Both members of struct __kernel_timespec have long long rank. -/
@[c_struct]
structure KernelTimespec where
  tv_sec : Int64
  tv_nsec : Int64

@[c_struct]
structure KernelItimerspec where
  it_interval : KernelTimespec
  it_value : KernelTimespec

/-- uaddr carries a user address encoded as __u64. The C slot is an integer. -/
@[c_struct]
structure FutexWaitv where
  val : UInt64
  uaddr : UInt64
  flags : UInt32
  __reserved : UInt32

end Linux
end Silmaril.LibC
