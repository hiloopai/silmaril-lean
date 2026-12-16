module

import Silmaril.Prelude.LibC.Reflection.Thms
meta import Silmaril.Prelude.LibC.Reflection.Thms

open Silmaril Silmaril.LibC Silmaril.LibC.Linux Silmaril.CReflect
open ScalarABI (CScalar)

private class Spelling (T : Type) where
  text : String

private instance : Spelling CChar := ⟨"char"⟩
private instance : Spelling UInt8 := ⟨"unsigned char"⟩
private instance : Spelling Int16 := ⟨"short"⟩
private instance : Spelling UInt16 := ⟨"unsigned short"⟩
private instance : Spelling Int32 := ⟨"int"⟩
private instance : Spelling UInt32 := ⟨"unsigned int"⟩
private instance : Spelling Int64 := ⟨"long long"⟩
private instance : Spelling UInt64 := ⟨"unsigned long long"⟩
private instance : Spelling CLong := ⟨"long"⟩
private instance : Spelling TimeT := ⟨"time_t"⟩
private instance : Spelling SusecondsT := ⟨"suseconds_t"⟩
private instance : Spelling SizeT := ⟨"size_t"⟩
private instance : Spelling SocklenT := ⟨"socklen_t"⟩
private instance : Spelling Void := ⟨"void"⟩
private instance : Spelling Iovec := ⟨"struct iovec"⟩
private instance : Spelling InAddr := ⟨"struct in_addr"⟩
private instance : Spelling Msghdr := ⟨"struct msghdr"⟩
private instance : Spelling Timespec := ⟨"struct timespec"⟩
private instance : Spelling Timeval := ⟨"struct timeval"⟩
private instance : Spelling KernelTimespec := ⟨"struct __kernel_timespec"⟩
private instance (T : Type) [Spelling T] : Spelling (TypedPtr T) := ⟨Spelling.text T ++ " *"⟩
private instance (T : Type) [Spelling T] (n : Nat) : Spelling (Vector T n) :=
  ⟨s!"{Spelling.text T}[{n}]"⟩

private abbrev Columns (s : Slots) := (i : Fin s.count) → Spelling (s.type (s.fromFin i))

private def check (expr : String) : IO Unit :=
  IO.println s!"_Static_assert({expr}, \"{expr}\");"

private def probe (tag : String) (T : Type) [HasShape T] [HasLayout T]
    [HasLayoutTree T CScalar] [HasBinding T CScalar] [CTypeLike T CScalar]
    [PointerMeta.Children T] [PointerMeta.Overrides T] [HasPointerInfo T] [PointerMeta.ArmInfo T]
    [PointerMeta.TagInfo (PointerMeta.tagType? (bindingOf T))] [PointerMeta.Full T CScalar]
    (cols : (j : Fin (shapeOf T).variants.count) →
        Columns ((shapeOf T).fields ((shapeOf T).variants.fromFin j)) := by
      repeat' first
      | (conv => arg 1; whnf)
        infer_instance
      | exact fun i => Fin.elim0 i
      | refine Fin.cases ?_ ?_) : IO Unit := do
  check s!"sizeof({tag}) == {(layoutOf T).size}"
  check s!"_Alignof({tag}) == {(layoutOf T).align}"
  for j in List.finRange (shapeOf T).variants.count do
    let v := (shapeOf T).variants.fromFin j
    let fields := (shapeOf T).fields v
    for i in List.finRange fields.count do
      let key := fields.fromFin i
      let name := fields.name key
      let actual := s!"__typeof__((({tag} *)0)->{name})"
      let f := (bindingOf T).field v key
      if (PointerMeta.fields T v).info i == .unknown then
        throw (IO.userError s!"missing metadata for {tag}.{name}")
      check s!"__builtin_types_compatible_p({actual}, {(cols j i).text})"
      check s!"offsetof({tag}, {name}) == {f.offset}"
      check s!"sizeof({actual}) == {f.node.layout.size}"
      check s!"_Alignof({actual}) == {f.node.layout.align}"

public def main : IO Unit := do
  IO.println "#define _GNU_SOURCE"
  for h in ["stddef.h", "stdint.h", "signal.h", "time.h", "poll.h", "sys/time.h",
      "sys/uio.h", "sys/socket.h", "netinet/in.h", "linux/time_types.h", "linux/futex.h"] do
    IO.println s!"#include <{h}>"
  IO.println "#if !defined(__linux__) || !defined(__x86_64__) || !defined(__LP64__) || !defined(__GLIBC__)"
  IO.println "#error expected Linux x86-64 LP64 and glibc"
  IO.println "#endif"
  check s!"__builtin_types_compatible_p(__typeof__(socket(0,0,0)), {Spelling.text SocketFD})"
  probe "struct timespec" Timespec
  probe "struct timeval" Timeval
  probe "struct itimerspec" Itimerspec
  probe "struct itimerval" Itimerval
  probe "struct iovec" Iovec
  probe "struct pollfd" Pollfd
  probe "union sigval" Sigval
  probe "struct in_addr" InAddr
  probe "struct sockaddr" Sockaddr
  probe "struct sockaddr_in" SockaddrIn
  probe "struct msghdr" Msghdr
  probe "struct mmsghdr" Mmsghdr
  probe "struct __kernel_timespec" KernelTimespec
  probe "struct __kernel_itimerspec" KernelItimerspec
  probe "struct futex_waitv" FutexWaitv
  for (expr, t, path) in [
      ("struct __kernel_itimerspec, it_value.tv_nsec", treeOf KernelItimerspec, [1, 1]),
      ("struct sockaddr_in, sin_addr.s_addr", treeOf SockaddrIn, [2, 0]),
      ("struct sockaddr_in, sin_zero[7]", treeOf SockaddrIn, [3, 7]),
      ("struct sockaddr, sa_data[13]", treeOf Sockaddr, [1, 13]),
      ("struct mmsghdr, msg_hdr.msg_iov", treeOf Mmsghdr, [0, 2])] do
    let some leaf := t.leafAt? path | throw (IO.userError s!"missing path for {expr}")
    check s!"offsetof({expr}) == {leaf.offset}"
