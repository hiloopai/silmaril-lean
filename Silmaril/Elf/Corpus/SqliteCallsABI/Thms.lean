module

public import Silmaril.Elf.Corpus.SqliteCallsABI.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteCallsABI.Jumps
import Silmaril.Proofs.Elf.Corpus.SqliteCallsABI.Abi

/-! # From the pinned SQLite callback to a typed SSA call -/

public section
namespace Silmaril.Elf.Corpus.SqliteCallsABI

open Silmaril.SSA.SQLite.CallsABI Silmaril.SSA.SQLite.CallsABI.X64
open Silmaril.X86.ABI Silmaril.Machine.SystemV.Abi
open Silmaril.Elf.Corpus.SqliteMutex.Unlock (atRip)
open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So
open Silmaril.Elf.Link.DynElf
open Silmaril.X86 (Word MState)
open Silmaril.X86.Ext.Wire (Platform step)

/-- The local function's name, kind, address and full extent in the ELF symbol table. -/
theorem symbol :
    Staged.Reader.PartIs F [⟨1128392, 24⟩, ⟨1173110, 18⟩] (Parse.symbol sh27 1128392) s26_166 ∧
    s26_166.name = "pthreadMutexEnter".toUTF8.data.toList.map UInt8.toBitVec ∧
    s26_166.kind = 2 ∧ s26_166.raw.value = enterAddress.toNat ∧
    s26_166.raw.size = enterBytes.length :=
  ⟨sym_26_166, by decide +kernel⟩

/-- The whole callback and the first PLT jump in the pinned executable segment. -/
theorem code :
    CodeAt F enterAddress.toNat enterBytes ∧ CodeAt F pltAddress.toNat pltBytes :=
  Proofs.Elf.Corpus.SqliteCallsABI.code

/-- The strong pthread_mutex_lock@GLIBC_2.2.5 reference in the pinned ELF. -/
theorem relocation : readLock.run (blobRead F) = some (jumpSlot, lockRef) :=
  Proofs.Elf.Corpus.SqliteCallsABI.relocation

/-- Retiring the complete callback changes only RIP. -/
theorem to_plt {platform : Platform} {caller bias : Word} {m : MState}
    (rip : m.core.rip = bias + enterAddress)
    (loaded : m.memory.fetchBytes (bias + enterAddress).toNat enterBytes.length = some enterBytes) :
    step platform caller m = .retired (atRip m (bias + pltAddress)) :=
  Proofs.Elf.Corpus.SqliteCallsABI.to_plt rip loaded

/-- The first PLT instruction jumps to the address in the slot. -/
theorem to_target {platform : Platform} {caller bias target : Word} {m : MState}
    (rip : m.core.rip = bias + pltAddress)
    (loaded : m.memory.fetchBytes (bias + pltAddress).toNat pltBytes.length = some pltBytes)
    (bound : Silmaril.X86.Ext.loadN m.memory (bias + BitVec.ofNat 64 jumpSlot.off) 8 = some target) :
    step platform caller m = .retired (atRip m target) :=
  Proofs.Elf.Corpus.SqliteCallsABI.to_target rip loaded bound

/-- Changing the entry PC and direct result type preserves the stack link and argument. -/
theorem forward_entry {call : Ffi.Call} {apart : Nat → Nat → Prop}
    (p target : Word)
    (pre : SysV.Precondition (sysvSig enterSig) (sysvArgs enterSig (p, ())) call apart) :
    SysV.Precondition (sysvSig pthreadMutexLock.sig) (sysvArgs pthreadMutexLock.sig (p, ()))
      (tailCall call target) apart :=
  Proofs.Elf.Corpus.SqliteCallsABI.forward_entry p target pre

/-- Discard the status while retaining the native return and the same write footprint. -/
theorem forward_return {call : Ffi.Call} {final : Ffi.State} {writes : Ffi.Footprint}
    (target : Word) (status : BitVec 32)
    (post : SysV.Postcondition (sysvSig pthreadMutexLock.sig)
      (sysvRet pthreadMutexLock.sig status) (tailCall call target) final writes) :
    SysV.Postcondition (sysvSig enterSig) (sysvRet enterSig ()) call final writes :=
  Proofs.Elf.Corpus.SqliteCallsABI.forward_return target status post

/-- For a captured return, transfer the checked trace and post-state to the SSA wrapper. -/
theorem checked_return {W E : Type} [DecidableEq W] [DecidableEq E]
    (m : Model W E) (f : Summary pthreadMutexLock.sig W E)
    (exactSummary : m pthreadMutexLock = Contract.ofSummary f)
    (links : Bindings) {p target : Word} {call : Ffi.Call} {final : Ffi.State}
    {status : BitVec 32} {writes : Ffi.Footprint} {apart : Nat → Nat → Prop}
    {tr : List E} {w w' : W}
    (resolved : links.foreign? "pthread_mutex_lock" = some target)
    (pre : SysV.Precondition (sysvSig enterSig) (sysvArgs enterSig (p, ())) call apart)
    (post : SysV.Postcondition (sysvSig pthreadMutexLock.sig)
      (sysvRet pthreadMutexLock.sig status) (tailCall call target) final writes)
    (checked : agrees pthreadMutexLock.sig f (p, ()) w tr w'
      (observeSysV? lockSite links (tailCall call target) final)) :
    lockSite.call m (p, ()) w tr status w' ∧ pthreadMutexEnter m p w tr () w' ∧
      SysV.Postcondition (sysvSig enterSig) (sysvRet enterSig ()) call final writes :=
  Proofs.Elf.Corpus.SqliteCallsABI.checked_return m f exactSummary links resolved pre post checked

/-- Connect the byte-level steps to the ABI entry consumed by `checked_return`.
The installed slot and provider identity are separate linking obligations. -/
theorem at_helper {platform : Platform} {bias target p : Word} {call : Ffi.Call}
    {apart : Nat → Nat → Prop}
    (pc : call.entry = bias + enterAddress)
    (loaded : Loaded bias target call.initial.machine)
    (pre : SysV.Precondition (sysvSig enterSig) (sysvArgs enterSig (p, ())) call apart) :
    let mid := atRip call.initial.machine (bias + pltAddress)
    step platform call.exit call.initial.machine = .retired mid ∧
    step platform call.exit mid = .retired (tailCall call target).initial.machine ∧
    SysV.Precondition (sysvSig pthreadMutexLock.sig) (sysvArgs pthreadMutexLock.sig (p, ()))
      (tailCall call target) apart :=
  Proofs.Elf.Corpus.SqliteCallsABI.at_helper pc loaded pre

end Silmaril.Elf.Corpus.SqliteCallsABI
