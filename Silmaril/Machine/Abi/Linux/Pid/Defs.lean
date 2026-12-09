module

public import Silmaril.Machine.Abi.Linux.Prot.Defs

/-!
# Signed Linux PID and TID value and selector codecs

This is an opt-in value codec for native x86-64 Linux LP64 and glibc 2.40
`pid_t` arguments. It reuses the existing signed 32-bit `Prot.CInt` raw,
signed, and unsigned views. A native register word is narrowed to its low 32
bits for this scoped C-int ABI view. Upper register bits are not interpreted as
part of the C value.

Positive process and thread IDs are representable values. They do not assert
process existence, namespace validity, or liveness. `kill` and `waitpid` have
separate selector domains because their zero, minus-one, and negative-group
roles are call-specific. `tgkill` has two positive IDs. `INT_MIN` is rejected
before a group magnitude is formed. Every rejected input, including a rejected
`tgkill` pair, retains its original raw CInt bits.

`WaitPidResult` is separate from the wait selector. Its zero case is an
explicit WNOHANG no-status interpretation, and its minus-one case is a libc
failure result. No selector meaning or errno is inferred from that result.

For the pinned Linux profile, the `kill` minus-one selector records the
broadcast candidate scope. Linux v6.16 still applies the syscall's ordinary
permission checks and excludes candidates whose virtual PID is at most one or
which are in the caller's thread group. The codec records this selector scope
without asserting that any candidate exists, is live, or will receive a signal.

The `waitpid` zero selector records children in the caller's process group.
The interpretation follows the POSIX `waitpid` rule for `pid == 0`, and a zero
libc result is classified as no status only under the caller's `WNOHANG`
observation.

Sources checked:

* POSIX.1-2024 `kill`:
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/kill.html>
* POSIX.1-2024 `waitpid`:
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/waitpid.html>
* Linux v6.16 `kill` selector exclusions and process-group scope:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/kernel/signal.c>
  The broadcast candidate filter is at lines 1591--1595 and requires
  `task_pid_vnr(p) > 1` with a different thread group.
* Linux v6.16 `tgkill` positivity checks:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/kernel/signal.c>
* Linux v6.16 `wait4` option validation before its `INT_MIN` guard:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/kernel/exit.c>
* Linux v6.16 syscall declarations and native low-32 argument wrappers:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/linux/syscalls.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/include/asm/syscall_wrapper.h>
* glibc 2.40 x86 `pid_t` typedef:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/x86/bits/typesizes.h>
* glibc 2.40 x86-64 syscall argument lowering:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/x86_64/sysdep.h>
* glibc 2.40 Linux `waitpid` wrapper through `wait4`:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/posix/waitpid.c>
-/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Pid

open Silmaril.Machine.Abi.Linux.Prot (CInt)

abbrev NativeWord := BitVec 64

abbrev int32Modulus : Nat := 4294967296
abbrev int32MinMagnitude : Nat := 2147483648

structure PositiveId where
  value : Nat
  positive : 0 < value
  fits : value < int32MinMagnitude
  deriving DecidableEq, Repr

def PositiveId.nat (value : PositiveId) : Nat := value.value
def PositiveId.int (value : PositiveId) : Int := Int.ofNat value.nat
def PositiveId.cInt (value : PositiveId) : CInt := ⟨BitVec.ofNat 32 value.nat⟩

def positiveOfNat (value : Nat) (positive : 0 < value)
    (fits : value < int32MinMagnitude) : PositiveId := ⟨value, positive, fits⟩

def cIntOfNat (value : Nat) : CInt := ⟨BitVec.ofNat 32 value⟩

def positiveOfRaw (raw : CInt) : Option PositiveId :=
  let value := raw.unsigned
  if positive : 0 < value then
    if fits : value < int32MinMagnitude then some (positiveOfNat value positive fits)
    else none
  else none

structure GroupId where
  value : Nat
  magnitude : 1 < value
  fits : value < int32MinMagnitude
  deriving DecidableEq, Repr

def GroupId.nat (value : GroupId) : Nat := value.value
def GroupId.cInt (value : GroupId) : CInt := cIntOfNat (int32Modulus - value.nat)

def groupOfRaw (raw : CInt) : Option GroupId :=
  let value := raw.unsigned
  if _intMin : value = int32MinMagnitude then none
  else if _negative : int32MinMagnitude < value then
    let magnitude := int32Modulus - value
    if _positive : 0 < magnitude then
      if fits : magnitude < int32MinMagnitude then
        if large : 1 < magnitude then some ⟨magnitude, large, fits⟩ else none
      else none
    else none
  else none

inductive SelectorShape where
  | positive (value : PositiveId)
  | callerGroup
  | allProcesses
  | processGroup (value : GroupId)
  | invalid
  deriving DecidableEq, Repr

def selectorShape (raw : CInt) : SelectorShape :=
  let value := raw.unsigned
  if value = 0 then .callerGroup
  else if value < int32MinMagnitude then
    match positiveOfRaw raw with
    | some positive => .positive positive
    | none => .invalid
  else if value = int32Modulus - 1 then .allProcesses
  else if value = int32MinMagnitude then .invalid
  else
    match groupOfRaw raw with
    | some group => .processGroup group
    | none => .invalid

inductive KillSelector where
  /-- A positive process ID, scoped to that process. -/
  | process (value : PositiveId)
  /-- The caller's process group, selected by `kill`'s zero argument. -/
  | callerGroup
  /-- The `kill(-1, sig)` broadcast candidate scope under Linux v6.16. -/
  | allProcesses
  /-- A process group selected by a negative `kill` argument. -/
  | processGroup (value : GroupId)
  deriving DecidableEq, Repr

inductive KillDecodeError where
  | unsupported (raw : CInt)
  deriving DecidableEq, Repr

def decodeKill (raw : CInt) : Except KillDecodeError KillSelector :=
  match selectorShape raw with
  | .positive value => .ok (.process value)
  | .callerGroup => .ok .callerGroup
  | .allProcesses => .ok .allProcesses
  | .processGroup value => .ok (.processGroup value)
  | .invalid => .error (.unsupported raw)

def encodeKill : KillSelector → CInt
  | .process value => value.cInt
  | .callerGroup => cIntOfNat 0
  | .allProcesses => cIntOfNat (int32Modulus - 1)
  | .processGroup value => value.cInt

inductive WaitPidSelector where
  /-- A positive child process ID. -/
  | child (value : PositiveId)
  /-- Children in the caller's process group, selected by `waitpid`'s zero argument. -/
  | callerGroup
  /-- Any child, selected by `waitpid`'s minus-one argument. -/
  | anyChild
  /-- Children in the positive-magnitude group selected by a negative argument. -/
  | processGroup (value : GroupId)
  deriving DecidableEq, Repr

inductive WaitPidDecodeError where
  | unsupported (raw : CInt)
  deriving DecidableEq, Repr

def decodeWaitPid (raw : CInt) : Except WaitPidDecodeError WaitPidSelector :=
  match selectorShape raw with
  | .positive value => .ok (.child value)
  | .callerGroup => .ok .callerGroup
  | .allProcesses => .ok .anyChild
  | .processGroup value => .ok (.processGroup value)
  | .invalid => .error (.unsupported raw)

def encodeWaitPid : WaitPidSelector → CInt
  | .child value => value.cInt
  | .callerGroup => cIntOfNat 0
  | .anyChild => cIntOfNat (int32Modulus - 1)
  | .processGroup value => value.cInt

structure TgkillArgs where
  tgid : PositiveId
  tid : PositiveId
  deriving DecidableEq, Repr

inductive TgkillDecodeError where
  | unsupported (tgid tid : CInt)
  deriving DecidableEq, Repr

def decodeTgkill (tgid tid : CInt) : Except TgkillDecodeError TgkillArgs :=
  match positiveOfRaw tgid, positiveOfRaw tid with
  | some tgid, some tid => .ok ⟨tgid, tid⟩
  | _, _ => .error (.unsupported tgid tid)

def encodeTgkill (value : TgkillArgs) : CInt × CInt :=
  (value.tgid.cInt, value.tid.cInt)

inductive WaitPidResult where
  /-- A positive child ID returned by libc. -/
  | child (value : PositiveId)
  /-- Zero returned with the caller's `WNOHANG` observation and no status. -/
  | noStatusWnohang
  /-- Minus one returned by libc to report failure. -/
  | failure
  /-- Any other raw libc result, retained exactly. -/
  | unexpected (raw : CInt)
  deriving DecidableEq, Repr

/-- Decode a libc `waitpid` result under the observed WNOHANG mode.
With `wnohang = true`, zero means no status was available. With
`wnohang = false`, zero remains an unexpected raw result. Minus one, positive
child IDs, and all other raw bits retain their stated result classes. -/
def decodeWaitPidResult (wnohang : Bool) (raw : CInt) : WaitPidResult :=
  if raw.unsigned = 0 then
    if wnohang then .noStatusWnohang else .unexpected raw
  else if raw.unsigned = int32Modulus - 1 then .failure
  else match positiveOfRaw raw with
  | some child => .child child
  | none => .unexpected raw

def encodeWaitPidResult : WaitPidResult → CInt
  | .child value => value.cInt
  | .noStatusWnohang => cIntOfNat 0
  | .failure => cIntOfNat (int32Modulus - 1)
  | .unexpected raw => raw

def cIntFromNative (raw : NativeWord) : CInt :=
  ⟨BitVec.truncate 32 raw⟩

/-- Store a CInt's raw bits in a native-width container. The zero-extension is
representation-only and supports the codec's native round-trip theorem. -/
def nativeFromCInt (raw : CInt) : NativeWord := BitVec.zeroExtend 64 raw.raw

def decodeKillNative (raw : NativeWord) : Except KillDecodeError KillSelector :=
  decodeKill (cIntFromNative raw)

def decodeWaitPidNative (raw : NativeWord) : Except WaitPidDecodeError WaitPidSelector :=
  decodeWaitPid (cIntFromNative raw)

def decodeTgkillNative (tgid tid : NativeWord) :
    Except TgkillDecodeError TgkillArgs :=
  decodeTgkill (cIntFromNative tgid) (cIntFromNative tid)

end Silmaril.Machine.Abi.Linux.Pid
