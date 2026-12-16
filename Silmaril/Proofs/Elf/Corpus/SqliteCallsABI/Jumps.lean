module

public import Silmaril.Elf.Corpus.SqliteCallsABI.Defs
public import Silmaril.Elf.Staged.Reader.Thms

/-! The staged reader windows and wire-step argument follow Silmaril's
`SqliteMutex.Unlock` proof for the distinct pthread unlock entry. -/

public section
namespace Silmaril.Proofs.Elf.Corpus.SqliteCallsABI

open Silmaril.Elf
open Silmaril.Elf.Corpus.SqliteCallsABI
open Silmaril.Elf.Corpus.SqliteMutex.Unlock (atRip)
open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So
open Silmaril.Elf.Staged.Reader
open Silmaril.Elf.Link.DynElf
open Silmaril.X86 (Word MState)
open Silmaril.X86.Ext.Wire

set_option maxRecDepth 4096

theorem code :
    CodeAt F enterAddress.toNat enterBytes ∧ CodeAt F pltAddress.toNat pltBytes :=
  ⟨codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
      (by decide +kernel) (by decide +kernel),
    codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
      (by decide +kernel) (by decide +kernel)⟩

theorem relocation : readLock.run (blobRead F) = some (jumpSlot, lockRef) :=
  (partIs_of_kbytes K.wf_true K.toByteArray_eq
    (ws := [⟨0, 568⟩, ⟨1109464, 464⟩, ⟨58000, 24⟩, ⟨4632, 24⟩,
      ⟨11352, 6523⟩, ⟨17876, 692⟩, ⟨18568, 96⟩])
    (p := readLock) (v := (jumpSlot, lockRef)) (by decide +kernel)).run

private def jump : Decoded := ⟨.canonical (.jmp 0xffffa54b), enterBytes⟩
private def got : Silmaril.X86.Ext.Mem := ⟨.rip, none, 0x000ffa72, fun _ => rfl⟩
private def indirect : Decoded := ⟨.jmpRM (.mem got), pltBytes⟩

theorem to_plt {platform : Platform} {caller bias : Word} {m : MState}
    (rip : m.core.rip = bias + enterAddress)
    (loaded : m.memory.fetchBytes (bias + enterAddress).toNat enterBytes.length = some enterBytes) :
    step platform caller m = .retired (atRip m (bias + pltAddress)) := by
  have fetch : m.memory.fetchBytes m.core.rip.toNat jump.length = some enterBytes := by
    rw [rip, show jump.length = enterBytes.length from rfl]
    exact loaded
  rw [step_of_fetch fetch (show decode enterBytes = some jump by decide +kernel)]
  have dst : bias + enterAddress + 5 + (0xffffa54b#32).signExtend 64 = bias + pltAddress := by
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have run : exec platform jump m.core m.memory =
      .ok (atRip m (bias + pltAddress)).core m.memory := by
    simp only [exec, jump, execWithLength, Silmaril.X86.Ext.execWithLength,
      Silmaril.X86.Ext.exec, Decoded.length, enterBytes, rip]
    rw [← dst]
    rfl
  rw [run]
  rfl

private theorem exec_indirect (platform : Platform) (m : MState)
    (src : Silmaril.X86.Ext.RM) (bs : List Silmaril.X86.Byte) (target : Word)
    (read : Silmaril.X86.Ext.readRM .q src m.core m.memory
      (m.core.rip + BitVec.ofNat 64 bs.length) = some target) :
    exec platform ⟨.jmpRM src, bs⟩ m.core m.memory = .ok (atRip m target).core m.memory := by
  change (match Silmaril.X86.Ext.readRM .q src m.core m.memory
      (m.core.rip + BitVec.ofNat 64 bs.length) with
    | none => Silmaril.X86.Ext.Result.dataFault
    | some dest => .ok { m.core with rip := dest } m.memory) = _
  rw [read]
  rfl

theorem to_target {platform : Platform} {caller bias target : Word} {m : MState}
    (rip : m.core.rip = bias + pltAddress)
    (loaded : m.memory.fetchBytes (bias + pltAddress).toNat pltBytes.length = some pltBytes)
    (bound : Silmaril.X86.Ext.loadN m.memory (bias + BitVec.ofNat 64 jumpSlot.off) 8 = some target) :
    step platform caller m = .retired (atRip m target) := by
  have fetch : m.memory.fetchBytes m.core.rip.toNat indirect.length = some pltBytes := by
    rw [rip, show indirect.length = pltBytes.length from rfl]
    exact loaded
  rw [step_of_fetch fetch (show decode pltBytes = some indirect by decide +kernel)]
  have address : got.addr m.core (m.core.rip + BitVec.ofNat 64 indirect.length) =
      bias + BitVec.ofNat 64 jumpSlot.off := by
    rw [rip]
    change bias + pltAddress + 6#64 + 0#64 + (0x000ffa72#32).signExtend 64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have read : Silmaril.X86.Ext.readRM .q (.mem got) m.core m.memory
      (m.core.rip + BitVec.ofNat 64 indirect.length) = some target := by
    simp only [Silmaril.X86.Ext.readRM, address, show Silmaril.X86.Ext.Sz.q.bytes = 8 from rfl,
      bound, Option.map_some]
    exact congrArg some (BitVec.setWidth_eq target)
  have run : exec platform indirect m.core m.memory = .ok (atRip m target).core m.memory :=
    exec_indirect platform m (.mem got) pltBytes target read
  have jumpOnly : ¬ (indirect.instr = .canonical .ret ∧ (atRip m target).core.rip = caller) := by
    rintro ⟨eq, _⟩
    cases eq
  simp only [run, ite_eq_right jumpOnly]
  rfl

end Silmaril.Proofs.Elf.Corpus.SqliteCallsABI
