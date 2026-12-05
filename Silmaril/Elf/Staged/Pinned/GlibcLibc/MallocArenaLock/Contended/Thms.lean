module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.Thms

/-! # The contended arena lock: file provenance, decoding, the 0/1/2 protocol

Each byte span is the file's bytes at a link-time address in the executable
segment, inside the extent of the looked-up symbol. The exchange decodes to one
locked dword access at `RDI`. The abstract lemmas read the exchange of 2 and
the release's wake decision against the ghost-owned lock of
`MallocArenaLock.Defs`; they are about values, not about any run. -/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended

open Silmaril.Elf Silmaril.Elf.Staged.Reader
open Silmaril.X86
open Silmaril.Elf.Staged.Pinned.GlibcLibc
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock (LockWord Lock Represents Acquire)

/-! ## Provenance -/

theorem waitLookup : Lookup F waitSelector (some waitEntry) :=
  ⟨_, parses, by decide +kernel⟩

theorem wakeLookup : Lookup F wakeSelector (some wakeEntry) :=
  ⟨_, parses, by decide +kernel⟩

/-- The wait helper's whole extent is these bytes, in the executable segment. -/
theorem waitCode : CodeAt F waitEntry.value waitBytes ∧ waitBytes.length = waitEntry.size :=
  ⟨codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3)
    (by decide +kernel) (by decide +kernel), rfl⟩

/-- The wake helper's whole extent is these bytes, in the executable segment. -/
theorem wakeCode : CodeAt F wakeEntry.value wakeBytes ∧ wakeBytes.length = wakeEntry.size :=
  ⟨codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3)
    (by decide +kernel) (by decide +kernel), rfl⟩

/-- The exchange of 2 is the helper's bytes at offset `0x10`. -/
theorem exchangeInWait :
    (waitBytes.drop (exchangeAddress - waitEntry.value)).take exchangeBytes.length = exchangeBytes :=
  by decide

/-- The malloc-side branch spans, inside `__libc_malloc@@GLIBC_2.2.5`. -/
theorem mallocCode :
    CodeAt F lockBranchAddress lockBranchBytes ∧ CodeAt F slowCallAddress slowCallBytes ∧
      CodeAt F wakeDecisionAddress wakeDecisionBytes ∧
      MallocArenaLock.entry.value ≤ lockBranchAddress ∧
      slowCallAddress + slowCallBytes.length ≤ MallocArenaLock.entry.value + MallocArenaLock.entry.size :=
  ⟨codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3)
      (by decide +kernel) (by decide +kernel),
    codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3)
      (by decide +kernel) (by decide +kernel),
    codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3)
      (by decide +kernel) (by decide +kernel), by decide, by decide⟩

/-- The `call` at `0xada1b` targets the wait helper's entry, and the `jne` at
the fast path's acquire targets that call. (`rel32` is relative to the end of
the instruction.) -/
theorem slowCallTargets :
    slowCallAddress + 8 + (0xfffeb5a0 : Nat) - 2 ^ 32 = waitEntry.value ∧
      lockBranchAddress + 6 + 0x22f = slowCallAddress ∧
      slowCallAddress + 13 + (0xfffffdc4 : Nat) - 2 ^ 32 = joinAddress ∧
      slowCallBytes.drop 4 = [0xa0, 0xb5, 0xfe, 0xff, 0xe9, 0xc4, 0xfd, 0xff, 0xff] ∧
      lockBranchBytes.drop 2 = [0x2f, 0x02, 0x00, 0x00] := by
  decide

theorem exchangeDecode : Atomic9.decode exchangeBytes = some (exchange, 2) := by decide +kernel

/-- The exchange is a locked read-modify-write of the whole dword at `RDI`. -/
theorem exchangeAccess (s : State) :
    MemEvent.atomic9Accesses exchange s 2 = [⟨.rmw, (s.read .rdi).toNat, 4, true⟩] := by
  simp [exchange, MemEvent.atomic9Accesses, MemEvent.atomic9NewAccesses, MemEvent.rmEv,
    MemEvent.memEv, Atomic9.tag, Atomic9.RM.isMem, Silmaril.X86.Ext.Mem.ofReg,
    Silmaril.X86.Ext.Mem.addr, Silmaril.X86.Ext.Sz.bytes]

/-! ## The 0/1/2 protocol on values -/

/-- The exchange of 2 keeps the representation: afterwards the word is
`contended` and represents `exchangeLock tid w lock`. -/
theorem exchange_represents {w : LockWord} {lock : Lock} (tid : Nat) (h : Represents w lock) :
    Represents .contended (exchangeLock tid w lock) := by
  cases w <;> cases lock <;> simp_all [Represents, exchangeLock]

/-- Reading `unlocked` is the acquire: the free lock becomes held by `tid`. -/
theorem exchange_acquires {lock : Lock} (tid : Nat) (h : Represents .unlocked lock) :
    Acquire tid lock (exchangeLock tid .unlocked lock) := by
  cases lock with
  | free => exact .free
  | held _ => exact h.elim

/-- Reading `locked` or `contended` is a failure to acquire: the lock stays
held by its owner, who is not changed by the exchange. -/
theorem exchange_fails {w : LockWord} {lock : Lock} (tid : Nat) (busy : w ≠ .unlocked)
    (h : Represents w lock) :
    exchangeLock tid w lock = lock ∧ ∃ owner, lock = .held owner := by
  cases w <;> cases lock <;> simp_all [exchangeLock, Represents]

/-- A release of a held lock wakes exactly when the word was `contended`. -/
theorem wakes_iff (w : LockWord) : wakes w = true ↔ w = .contended := by
  cases w <;> decide

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended
