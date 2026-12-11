module

public import Silmaril.Elf.Corpus.SqliteGlobalVersion.Context.Defs
public import Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.Leaves
import Silmaril.X86.Ext.Lemmas

/-! # The machine side of `sqlite3_libversion`

The canonical `-O2` body is `mov rax, [rip + 0xfb7b1]; ret`. The load reads the
resolved GOT slot, which the context relates to `globalAddress`, so every System
V call reaches one first return with that address in RAX, the ABI restored and
memory unchanged (`returns`). `witness` is a joint entry for every caller
payload: one region maps every address, and the return word, the code, the GOT
slot, the version bytes and the payload are installed at disjoint addresses.
-/

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context

open Silmaril.X86 (State MState Word Byte Reg popWord_of_readBytes)
open Silmaril.X86.Ext (Instr Loaded fetch exec decode)
open Silmaril.Process (Memory Region)
open Silmaril.X86.FnContract (AbiEntry AbiReturn FirstReturn RunsIn retOf)
open Silmaril.Elf.Corpus.SqliteGlobalVersion
open Silmaril.Elf.Corpus.SqliteGlobalVersion.Context (placement context)
open Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence (open_step fetch_at rip_add
  not_returned)
open Silmaril.Machine.LittleEndian (encodeWords)

/-! ## The run -/

/-- The RIP-relative operand of the resolved GOT slot. -/
def gotMem : Silmaril.X86.Ext.Mem := ⟨.rip, none, 0xfb7b1#32, fun _ => rfl⟩

/-- The load of the resolved GOT slot. -/
abbrev gotLoad : Instr := .load .q .rax gotMem

theorem decode_load : decode ((placement.code.drop 0).take 7) = some (gotLoad, 7) := by
  cbv

theorem decode_ret : decode ((placement.code.drop 7).take 1) = some (.ret, 1) := by
  cbv

theorem gotLoad_length : gotLoad.length = 7 :=
  (Silmaril.X86.Ext.decode_length decode_load).1.symm

/-- RIP-relative from the end of the load at `functionAddress`, the GOT slot. -/
theorem gotMem_addr (s : State) :
    gotMem.addr s (BitVec.ofNat 64 functionAddress + BitVec.ofNat 64 0 + BitVec.ofNat 64 7) =
      BitVec.ofNat 64 gotAddress := by
  simp [Silmaril.X86.Ext.Mem.addr, gotMem, Silmaril.X86.Ext.Base.value, functionAddress,
    gotAddress]

/-- The state after the load: RAX holds the slot, RIP is past the load. -/
def afterLoad (s : State) (v : Word) : State :=
  { s.write .rax v with rip := s.rip + BitVec.ofNat 64 gotLoad.length }

private theorem calleeSaved_ne :
    ∀ r ∈ Silmaril.X86.sysv64.calleeSaved, r ≠ .rsp ∧ r ≠ .rax := by
  decide

/-- **Every System V call reaches one first return** with the GOT slot's value
in RAX, the ABI restored and memory unchanged. -/
theorem returns {m : MState}
    (call : Silmaril.Project.Shapes.SysV.CallEntry placement Source.signature 0 .nil m)
    (abi : AbiEntry m.core m.memory)
    (slot : Silmaril.X86.Ext.loadN m.memory (BitVec.ofNat 64 gotAddress) 8 =
      some (BitVec.ofNat 64 globalAddress)) :
    ∃ t, FirstReturn Silmaril.X86.Open.isa m t ∧
      AbiReturn m.core m.memory t.core ∧ t.memory = m.memory ∧
      t.core.read .rax = BitVec.ofNat 64 globalAddress := by
  obtain ⟨loaded, rip0⟩ := call.entered
  have rip0 : m.core.rip = BitVec.ofNat 64 functionAddress + BitVec.ofNat 64 0 := rip0
  -- the load
  let c := afterLoad m.core (BitVec.ofNat 64 globalAddress)
  have haddr : gotMem.addr m.core (m.core.rip + BitVec.ofNat 64 gotLoad.length) =
      BitVec.ofNat 64 gotAddress := by
    rw [rip0, gotLoad_length]
    exact gotMem_addr m.core
  have slot' : Silmaril.X86.Ext.loadN m.memory (BitVec.ofNat 64 gotAddress)
      Silmaril.X86.Ext.Sz.q.bytes = some (BitVec.ofNat 64 globalAddress) := slot
  have hx : exec gotLoad m.core m.memory = .ok c m.memory := by
    rw [Silmaril.X86.Ext.exec_load, haddr, slot']
    rfl
  have step1 : Silmaril.X86.Open.step m = some ⟨c, m.memory⟩ :=
    open_step (fetch_at (offset := 0) (len := 7) loaded rip0 (by decide)
      decode_load) hx
  have csp : c.read .rsp = m.core.read .rsp :=
    State.read_write_other m.core .rax .rsp (BitVec.ofNat 64 globalAddress) (by decide)
  -- ret
  have rip1 : c.rip = BitVec.ofNat 64 functionAddress + BitVec.ofNat 64 7 := by
    change m.core.rip + BitVec.ofNat 64 gotLoad.length = _
    rw [gotLoad_length, rip_add rip0]
  let fin : State := { c.write .rsp (c.read .rsp + 8#64) with rip := retOf m.core m.memory }
  have hx2 : exec .ret c m.memory = .ok fin m.memory := by
    have ret : m.memory.readBytes (c.read .rsp).toNat 8 =
        some (encodeWords [retOf m.core m.memory]) := by
      rw [csp]
      exact abi.returnAddress
    rw [Silmaril.X86.Ext.exec_ret]
    simp only [Silmaril.X86.Insn.exec, popWord_of_readBytes ret, Option.map_some]
    rfl
  have step2 : Silmaril.X86.Open.step ⟨c, m.memory⟩ = some ⟨fin, m.memory⟩ :=
    open_step (fetch_at (offset := 7) (len := 1) loaded rip1 (by decide) decode_ret) hx2
  refine ⟨⟨fin, m.memory⟩, ⟨.step (not_returned (.inl rfl)) step1
      (.step (not_returned (.inl csp)) step2 (.refl _)), rfl, ?_⟩, ⟨rfl, ?_, fun r hr => ?_⟩,
    rfl, ?_⟩
  · change (c.write .rsp (c.read .rsp + 8#64)).read .rsp = m.core.read .rsp + 8#64
    rw [State.read_write_same, csp]
  · change (c.write .rsp (c.read .rsp + 8#64)).read .rsp = m.core.read .rsp + 8#64
    rw [State.read_write_same, csp]
  · obtain ⟨hsp, hax⟩ := calleeSaved_ne r hr
    change (c.write .rsp (c.read .rsp + 8#64)).read r = _
    rw [State.read_write_other _ _ _ _ hsp]
    exact State.read_write_other m.core .rax r (BitVec.ofNat 64 globalAddress) hax
  · change (c.write .rsp (c.read .rsp + 8#64)).read .rax = _
    rw [State.read_write_other _ _ _ _ (by decide)]
    exact State.read_write_same m.core .rax (BitVec.ofNat 64 globalAddress)

/-! ## A joint entry for every payload -/

/-- One region that maps every address readable, writable and executable. -/
def allRegion : Region := ⟨0, 2 ^ 64, ⟨true, true, true⟩⟩

/-- The return word `0`. -/
def retBytes : List Byte := encodeWords [0]

/-- The resolved GOT slot. -/
def gotBytes : List Byte := encodeWords [BitVec.ofNat 64 globalAddress]

/-- The caller payload. -/
def payloadBytes (p : Initialization.Payload) : List Byte := List.ofFn p

/-- The witness stack pointer: `8 mod 16`, more than 64 KiB above the unrelated bytes. -/
def stackAddress : Nat := 4194312

/-- The return word, the code, the GOT slot, the version bytes and the payload. -/
def witnessMemory (p : Initialization.Payload) : Memory :=
  ⟨[allRegion], Memory.install (Memory.install (Memory.install (Memory.install
    (Memory.install ∅ stackAddress retBytes) functionAddress functionCode) gotAddress gotBytes)
      globalAddress globalBytes) Initialization.unrelatedAddress (payloadBytes p)⟩

/-- The witness: RSP at `stackAddress`, RIP at the function, the other registers zero. -/
def witness (p : Initialization.Payload) : MState :=
  ⟨⟨fun r => if r = .rsp then BitVec.ofNat 64 stackAddress else 0, placement.entry,
    ⟨none, none, none, none, none, none⟩, 0⟩, witnessMemory p⟩

theorem witness_permitted (p : Initialization.Payload) (acc : Silmaril.Process.Access)
    (a n : Nat) (h : a + n ≤ 2 ^ 64) (ha : a < 2 ^ 64) : (witnessMemory p).Permitted acc a n := by
  simp only [Memory.Permitted, Memory.checkSpan_iff]
  refine ⟨by simp only [Silmaril.Process.addressLimit]; omega,
    by simp only [Silmaril.Process.addressLimit]; omega, ?_⟩
  intro i hi
  have hlt : a + i < 18446744073709551616 := by omega
  cases acc <;>
    simp [Memory.permits, witnessMemory, allRegion, Region.Contains,
      Silmaril.Process.Permissions.allows, hlt]

theorem payload_get (p : Initialization.Payload) (j : Nat) (hj : j < 64) :
    (witnessMemory p).bytes.get? (Initialization.unrelatedAddress + j) = some (p ⟨j, hj⟩) := by
  have h : j < (payloadBytes p).length := by simpa [payloadBytes] using hj
  simp only [witnessMemory]
  rw [Memory.install_get _ _ _ _ h]
  simp only [payloadBytes, List.getElem_ofFn]

theorem global_get (p : Initialization.Payload) (j : Nat) (hj : j < 7) :
    (witnessMemory p).bytes.get? (globalAddress + j) = globalBytes[j]? := by
  have h1 : globalAddress + j < Initialization.unrelatedAddress ∨
      Initialization.unrelatedAddress + (payloadBytes p).length ≤ globalAddress + j := by
    simp only [payloadBytes, List.length_ofFn, Initialization.unrelatedAddress, globalAddress]
    omega
  have h2 : j < globalBytes.length := by simpa [globalBytes] using hj
  simp only [witnessMemory]
  rw [Memory.install_outside _ _ _ _ h1, Memory.install_get _ _ _ _ h2,
    List.getElem?_eq_getElem h2]

theorem got_get (p : Initialization.Payload) (j : Nat) (hj : j < gotBytes.length) :
    (witnessMemory p).bytes.get? (gotAddress + j) = some gotBytes[j] := by
  have hj' : j < 8 := by simpa [gotBytes] using hj
  have h1 : gotAddress + j < Initialization.unrelatedAddress ∨
      Initialization.unrelatedAddress + (payloadBytes p).length ≤ gotAddress + j := by
    simp only [payloadBytes, List.length_ofFn, Initialization.unrelatedAddress, gotAddress]
    omega
  have h2 : gotAddress + j < globalAddress ∨ globalAddress + globalBytes.length ≤ gotAddress + j := by
    simp only [globalBytes, List.length_cons, List.length_nil, globalAddress, gotAddress]
    omega
  simp only [witnessMemory]
  rw [Memory.install_outside _ _ _ _ h1, Memory.install_outside _ _ _ _ h2,
    Memory.install_get _ _ _ _ hj]

theorem code_get (p : Initialization.Payload) (j : Nat) (hj : j < functionCode.length) :
    (witnessMemory p).bytes.get? (functionAddress + j) = some functionCode[j] := by
  have hj' : j < 8 := by simpa [functionCode] using hj
  have h1 : functionAddress + j < Initialization.unrelatedAddress ∨
      Initialization.unrelatedAddress + (payloadBytes p).length ≤ functionAddress + j := by
    simp only [payloadBytes, List.length_ofFn, Initialization.unrelatedAddress, functionAddress]
    omega
  have h2 : functionAddress + j < globalAddress ∨
      globalAddress + globalBytes.length ≤ functionAddress + j := by
    simp only [globalBytes, List.length_cons, List.length_nil, globalAddress, functionAddress]
    omega
  have h3 : functionAddress + j < gotAddress ∨ gotAddress + gotBytes.length ≤ functionAddress + j := by
    simp only [gotBytes, Silmaril.X86.length_encodeWords_singleton, gotAddress, functionAddress]
    omega
  simp only [witnessMemory]
  rw [Memory.install_outside _ _ _ _ h1, Memory.install_outside _ _ _ _ h2,
    Memory.install_outside _ _ _ _ h3, Memory.install_get _ _ _ _ hj]

theorem ret_get (p : Initialization.Payload) (j : Nat) (hj : j < retBytes.length) :
    (witnessMemory p).bytes.get? (stackAddress + j) = some retBytes[j] := by
  have hj' : j < 8 := by simpa [retBytes] using hj
  have h1 : stackAddress + j < Initialization.unrelatedAddress ∨
      Initialization.unrelatedAddress + (payloadBytes p).length ≤ stackAddress + j := by
    simp only [payloadBytes, List.length_ofFn, Initialization.unrelatedAddress, stackAddress]
    omega
  have h2 : stackAddress + j < globalAddress ∨
      globalAddress + globalBytes.length ≤ stackAddress + j := by
    simp only [globalBytes, List.length_cons, List.length_nil, globalAddress, stackAddress]
    omega
  have h3 : stackAddress + j < gotAddress ∨ gotAddress + gotBytes.length ≤ stackAddress + j := by
    simp only [gotBytes, Silmaril.X86.length_encodeWords_singleton, gotAddress, stackAddress]
    omega
  have h4 : stackAddress + j < functionAddress ∨
      functionAddress + functionCode.length ≤ stackAddress + j := by
    simp only [functionCode, List.length_cons, List.length_nil, functionAddress, stackAddress]
    omega
  simp only [witnessMemory]
  rw [Memory.install_outside _ _ _ _ h1, Memory.install_outside _ _ _ _ h2,
    Memory.install_outside _ _ _ _ h3, Memory.install_outside _ _ _ _ h4,
    Memory.install_get _ _ _ _ hj]

theorem witness_loaded (p : Initialization.Payload) :
    Loaded (witnessMemory p) placement.base placement.code := by
  have := Memory.readWith_eq (witnessMemory p) .execute functionAddress functionCode
    (witness_permitted p _ _ _ (by simp [functionCode, functionAddress])
      (by simp [functionAddress]))
    fun i hi => code_get p i hi
  simpa [Loaded, Memory.fetchBytes, placement, functionAddress] using this

theorem witness_ret (p : Initialization.Payload) :
    (witnessMemory p).readBytes stackAddress 8 = some retBytes := by
  have := Memory.readWith_eq (witnessMemory p) .read stackAddress retBytes
    (witness_permitted p _ _ _ (by simp [retBytes, stackAddress]) (by simp [stackAddress]))
    fun i hi => ret_get p i hi
  simpa [Memory.readBytes, retBytes] using this

theorem witness_slot (p : Initialization.Payload) :
    Silmaril.X86.Ext.loadN (witnessMemory p) (BitVec.ofNat 64 gotAddress) 8 =
      some (BitVec.ofNat 64 globalAddress) := by
  have read := Memory.readWith_eq (witnessMemory p) .read gotAddress gotBytes
    (witness_permitted p _ _ _ (by simp [gotBytes, gotAddress]) (by simp [gotAddress]))
    fun i hi => got_get p i hi
  have read : (witnessMemory p).readBytes (BitVec.ofNat 64 gotAddress).toNat 8 = some gotBytes := by
    simpa [Memory.readBytes, gotBytes, gotAddress] using read
  rw [Silmaril.X86.Ext.loadN_of_readBytes read]
  decide +kernel

theorem witness_rsp (p : Initialization.Payload) :
    (witness p).core.read .rsp = BitVec.ofNat 64 stackAddress := rfl

theorem witness_rspOf (p : Initialization.Payload) :
    Silmaril.Project.Shapes.SysV.rspOf (witness p) = stackAddress := by
  simp [Silmaril.Project.Shapes.SysV.rspOf, witness_rsp, stackAddress]

/-- The witness meets the context's machine entry. -/
theorem witness_machineEntry (p : Initialization.Payload) :
    context.machineEntry p (witness p) := by
  refine ⟨⟨⟨witness_loaded p, rfl⟩, trivial, Nat.zero_le _, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [witness_rspOf]
    exact witness_permitted p _ _ _ (by simp [stackAddress]) (by simp [stackAddress])
  · rw [witness_rspOf]
    exact witness_permitted p _ _ _ (by simp [stackAddress]) (by simp [stackAddress])
  · left
    rw [witness_rspOf]
    simp [placement, functionCode, functionAddress, stackAddress]
  · rw [witness_rsp]
    simp [Initialization.unrelatedAddress, stackAddress]
  · exact witness_permitted p _ _ _ (by simp [globalAddress]) (by simp [globalAddress])
  · exact witness_permitted p _ _ _ (by simp [gotAddress]) (by simp [gotAddress])
  · exact witness_permitted p _ _ _ (by simp [Initialization.unrelatedAddress])
      (by simp [Initialization.unrelatedAddress])

/-- The witness holds the resolved GOT slot, the version bytes and the payload. -/
theorem witness_related (p : Initialization.Payload) (s : Silmaril.Cerberus.Core.Dynamics.State) :
    context.related p s (witness p) :=
  ⟨witness_slot p, fun j => global_get p j.val j.isLt, fun j => payload_get p j.val j.isLt⟩

/-- The witness meets the System V entry obligations, with return address `0`. -/
theorem witness_abi (p : Initialization.Payload) : AbiEntry (witness p).core (witness p).memory := by
  have ret : (witness p).memory.readBytes ((witness p).core.read .rsp).toNat 8 =
      some (encodeWords [0]) := by
    rw [witness_rsp]
    change (witnessMemory p).readBytes _ 8 = _
    simpa [stackAddress, retBytes] using witness_ret p
  refine ⟨?_, ?_⟩
  · rw [witness_rsp]
    simp [stackAddress]
  · rw [Silmaril.X86.FnContract.retOf_of_readBytes ret]
    exact ret

end Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context
