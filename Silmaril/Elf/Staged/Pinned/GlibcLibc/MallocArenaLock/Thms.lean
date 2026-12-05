module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.Thms

/-! # The pinned `__libc_malloc` arena lock sites: bytes, decoding, footprint

Each site's bytes are the file's bytes at a link-time address in the
executable segment, inside the extent of the looked-up `__libc_malloc`. Each
decodes to one locked dword access at `R12`, the arena's `mutex` field. -/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock

open Silmaril.Elf Silmaril.Elf.Staged.Reader
open Silmaril.X86

theorem lookup : Lookup F selector (some entry) :=
  ⟨_, parses, by decide +kernel⟩

/-- The acquire bytes are in the file, inside the selected symbol's extent. -/
theorem acquireCode :
    CodeAt F acquireAddress acquireBytes ∧
      entry.value ≤ acquireAddress ∧ acquireAddress + acquireBytes.length ≤ entry.value + entry.size :=
  ⟨codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3)
    (by decide +kernel) (by decide +kernel), by decide, by decide⟩

/-- The release bytes are in the file, inside the selected symbol's extent. -/
theorem releaseCode :
    CodeAt F releaseAddress releaseBytes ∧
      entry.value ≤ releaseAddress ∧ releaseAddress + releaseBytes.length ≤ entry.value + entry.size :=
  ⟨codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3)
    (by decide +kernel) (by decide +kernel), by decide, by decide⟩

theorem acquireDecode : Atomic9.decode acquireBytes = some (acquire, 6) := by decide +kernel

theorem releaseDecode : Atomic9.decode releaseBytes = some (release, 4) := by decide +kernel

/-- The acquire is a locked read-modify-write of the whole dword at `R12`. -/
theorem acquireAccess (s : State) :
    MemEvent.atomic9Accesses acquire s 6 = [⟨.rmw, (s.read .r12).toNat, 4, true⟩] := by
  simp [acquire, MemEvent.atomic9Accesses, MemEvent.atomic9NewAccesses, MemEvent.rmEv,
    MemEvent.memEv, Atomic9.tag, Silmaril.X86.Ext.Mem.ofReg,
    Silmaril.X86.Ext.Mem.addr, Silmaril.X86.Ext.Sz.bytes]

/-- The release is a locked read-modify-write of the whole dword at `R12`. -/
theorem releaseAccess (s : State) :
    MemEvent.atomic9Accesses release s 4 = [⟨.rmw, (s.read .r12).toNat, 4, true⟩] := by
  simp [release, MemEvent.atomic9Accesses, MemEvent.atomic9NewAccesses, MemEvent.rmEv,
    MemEvent.memEv, Atomic9.tag, Atomic9.RM.isMem, Silmaril.X86.Ext.Mem.ofReg,
    Silmaril.X86.Ext.Mem.addr, Silmaril.X86.Ext.Sz.bytes]

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
