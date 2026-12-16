module

public import Silmaril.X86.ABI.SQLite.CallsABI.Thms
public import Silmaril.Elf.Corpus.SqliteMutex.Unlock.Thms

/-! # The SQLite pthread entry and its versioned PLT reference

All addresses in the file are link-time VAs. The execution statements
allow a common load bias and require the actual bytes and populated slot.
-/

@[expose] public section
namespace Silmaril.Elf.Corpus.SqliteCallsABI

open Silmaril.Elf.Link.DynElf
open Silmaril.SSA.SQLite.CallsABI
open Silmaril.Machine.SystemV.Abi
open Silmaril.X86 (Word Byte)
open Silmaril.Elf.Corpus.SqliteMutex.Unlock (atRip)

def enterAddress : Word := 0x15590
def pltAddress : Word := 0xfae0
def enterBytes : List Byte := [0xe9, 0x4b, 0xa5, 0xff, 0xff]
def pltBytes : List Byte := [0xff, 0x25, 0x72, 0xfa, 0x0f, 0x00]

def jumpSlot : Link.DynElf.Elf.Rela := ⟨0x10f558, 7, 66, 0⟩

def lockRef : Link.DynElf.Elf.Ref :=
  ⟨"pthread_mutex_lock".toUTF8.data.toList.map UInt8.toNat, false,
    some ⟨"GLIBC_2.2.5".toUTF8.data.toList.map UInt8.toNat, 157882997, false⟩⟩

/-- Read DT_JMPREL entry 171 and follow its symbol and version indices. -/
def readLock : Rd (Link.DynElf.Elf.Rela × Link.DynElf.Elf.Ref) := do
  let dyn ← Elf.dynInfo
  let base ← Rd.ofOption (dyn.tagOff Elf.DT_JMPREL)
  Rd.guard (171 < (dyn.tag Elf.DT_PLTRELSZ).getD 0 / 24)
  let row ← Elf.rela (base + 24 * 171)
  let ref ← Elf.refOf dyn row.sym
  pure (row, ref)

def enterSig : Sig := ⟨[.ptr], none⟩

/-- A tail jump reuses the incoming return link. The callee's initial
registers, memory and auxiliary ABI observations are unchanged. -/
def tailCall (call : Ffi.Call) (target : Word) : Ffi.Call :=
  { call with
    entry := target
    initial := { call.initial with machine := atRip call.initial.machine target } }

structure Loaded (bias target : Word) (m : Silmaril.X86.MState) : Prop where
  enter : m.memory.fetchBytes (bias + enterAddress).toNat enterBytes.length = some enterBytes
  plt : m.memory.fetchBytes (bias + pltAddress).toNat pltBytes.length = some pltBytes
  slot : Silmaril.X86.Ext.loadN m.memory (bias + BitVec.ofNat 64 jumpSlot.off) 8 = some target

end Silmaril.Elf.Corpus.SqliteCallsABI
