module

public import Silmaril.Elf.Corpus.SqliteAssembly.Checks
public import Silmaril.Elf.Corpus.SqliteBufferLeaves.Thms
public import Silmaril.Elf.Corpus.SqliteTranslationRecord.Thms
public import Silmaril.Elf.Exe.Thms
public import Silmaril.X86.PureLeaf.Thms
public import Silmaril.X86.Open9.Thms
public import Silmaril.Process.CLI.X86Linux.Silent
import Silmaril.Elf.Link.ElfBind.Thms
import Silmaril.X86.Ext9.Thms

/-! # Proofs for the SQLite ELF loader → leaf → ISA/process seam -/

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam

open Silmaril.Elf
open Silmaril.Elf.Link
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteAssembly (returnOne returnOneBody returnOne_checked)
open Silmaril.Elf.Corpus.SqliteBufferLeaves
open Silmaril.Elf.Corpus.SqliteTranslationRecord (threadsafeDecl threadsafe_codeAt)
open Silmaril.Machine.Execution (Reaches)
open Silmaril.Process (Memory)
open Silmaril.Process.CLI
open Silmaril.Process.CLI.X86Linux (runs_of_ext_returns)
open Silmaril.X86 (MState Word)
open Silmaril.X86.Link (Blob)
open Silmaril.X86.PureLeaf

theorem entryMapped_of_roLoaded {file : Blob} {f : FunctionObject} {bias : Word} {m : MState}
    (code : ElfBind.CodeAt file (f.region.base + f.entryOffset) f.body)
    (placement : ElfBind.Placement file bias)
    (loaded : ElfBind.RoLoaded file bias m.memory)
    (fits : bias.toNat + f.region.base + f.entryOffset + f.body.length < 2 ^ 47)
    (rip : m.core.rip = bias + BitVec.ofNat 64 (f.region.base + f.entryOffset)) :
    EntryMapped f bias.toNat m := by
  have ⟨hfetch, hadd, _⟩ := ElfBind.code_loaded code placement loaded
  have hbase : (f.atBias bias.toNat).base = bias.toNat + (f.region.base + f.entryOffset) := by
    simp [FunctionObject.atBias, Nat.add_assoc]
  have hfits : (f.atBias bias.toNat).base + f.body.length < 2 ^ 47 := by
    simpa [FunctionObject.atBias, Nat.add_assoc] using fits
  have hrip : m.core.rip = BitVec.ofNat 64 (f.atBias bias.toNat).base := by
    apply BitVec.eq_of_toNat_eq
    rw [rip, hadd, hbase, BitVec.toNat_ofNat]
    have hlt : bias.toNat + (f.region.base + f.entryOffset) < 2 ^ 64 := by omega
    exact (Nat.mod_eq_of_lt hlt).symm
  have hfetch' : m.memory.fetchBytes (f.atBias bias.toNat).base (f.atBias bias.toNat).bytes.length =
      some (f.atBias bias.toNat).bytes := by
    rw [hadd] at hfetch
    simpa [FunctionObject.atBias, Nat.add_assoc] using hfetch
  have hloaded : (f.atBias bias.toNat).LoadedIn m.memory :=
    Silmaril.X86.Decompile.Region.loadedIn_of_fetchBytes
      (by
        change (f.atBias bias.toNat).base + f.body.length < Silmaril.Process.addressLimit
        simp only [Silmaril.Process.addressLimit]
        omega)
      hfetch'
  exact ⟨hfits, hrip, hloaded⟩

theorem entryMapped_of_exeLoaded {file : Blob} {fs : List Blob} {f : FunctionObject}
    {bias : Word} {bs : List Word} {ifn : Word → Option Word} {lazy : Bool} {res : Word}
    {m : MState}
    (code : ElfBind.CodeAt file (f.region.base + f.entryOffset) f.body)
    (placement : ElfBind.Placement file bias)
    (noTextRel : Exe.NoTextRelD file lazy)
    (loaded : Dyn.ExeLoaded (file :: fs) (bias :: bs) ifn lazy res m.memory)
    (fits : bias.toNat + f.region.base + f.entryOffset + f.body.length < 2 ^ 47)
    (rip : m.core.rip = bias + BitVec.ofNat 64 (f.region.base + f.entryOffset)) :
    EntryMapped f bias.toNat m :=
  entryMapped_of_roLoaded code placement
    (Exe.roLoaded_of_exeLoaded placement noTextRel loaded) fits rip

theorem firstReturn_to_open9 {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) :
    Reaches Silmaril.X86.Open9.step m final ∧ final.core.rip = exit :=
  Silmaril.X86.Open9.returns_open9 (Silmaril.X86.Ext9.returns_of_ext trace.returns)

theorem firstReturn_to_cli {E : Env} (lens : E.MemoryLens) {exit : Word} {slot n : Nat}
    {m final : MState} {s : E.State}
    (running : E.exited s = none) (mem : E.memory s = m.memory)
    (trace : FirstReturn exit slot n m final) :
    Proc.Runs Process.CLI.X86Linux.isa E ⟨m.core, s⟩ [] ⟨final.core, E.withMemory s final.memory⟩ :=
  runs_of_ext_returns lens running mem trace.returns

theorem returnOne_first_return {bias : Nat} {m : MState} {exit : Word}
    (mapped : EntryMapped returnOne.functionObject bias m) (call : CallReady m exit) :
    ∃ final,
      FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exit ∧
      final.memory = m.memory := by
  have hchk : checkRegisters returnOne.functionObject [.move32 .eax 1] = true := by
    simpa [returnOneBody, Silmaril.Elf.LeafBundle.checkRegisterBody] using returnOne_checked
  have hreg : RegisterCorrect returnOne.functionObject [.move32 .eax 1] :=
    check_registers_sound hchk
  have htrace := hreg mapped call
  refine ⟨finishRegisters m exit (evalRegisterOps [.move32 .eax 1] m.core), htrace, ?_, rfl, rfl⟩
  simp [finishRegisters, evalRegisterOps, RegisterOp.eval, WriteReg32.reg,
    Silmaril.X86.State.read, Silmaril.X86.State.write]

theorem returnOne_open9 {bias : Nat} {m : MState} {exit : Word}
    (mapped : EntryMapped returnOne.functionObject bias m) (call : CallReady m exit) :
    ∃ final,
      Reaches Silmaril.X86.Open9.step m final ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exit ∧
      final.memory = m.memory := by
  obtain ⟨final, htrace, hrax, hrip, hmem⟩ := returnOne_first_return mapped call
  exact ⟨final, (firstReturn_to_open9 htrace).1, hrax, hrip, hmem⟩

theorem returnOne_cli_linux {bias : Nat} {m : MState} {exit : Word}
    {s : Silmaril.Process.Syscall.State}
    (running : s.exited = none) (mem : s.memory = m.memory)
    (mapped : EntryMapped returnOne.functionObject bias m) (call : CallReady m exit) :
    ∃ final : MState,
      Proc.Runs Process.CLI.X86Linux.isa Env.linux ⟨m.core, s⟩ [] ⟨final.core, s⟩ ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exit ∧
      final.memory = m.memory := by
  obtain ⟨final, htrace, hrax, hrip, hmem⟩ := returnOne_first_return mapped call
  have hrun := firstReturn_to_cli Env.linux_memoryLens running mem htrace
  have hself : Env.linux.withMemory s final.memory = s := by
    rw [hmem, ← mem]
    exact Env.linux_memoryLens.withMemory_self s
  rw [hself] at hrun
  exact ⟨final, hrun, hrax, hrip, hmem⟩

private def threadsafeObj : FunctionObject :=
  Elf.TranslationRecord.pureObject threadsafeDecl

private def threadsafeProg : Program := ⟨.constant 1, []⟩

private theorem threadsafe_prog_checks :
    check threadsafeObj threadsafeProg = true := by
  decide +kernel

theorem og_threadsafe_of_exeLoaded {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState} {exit : Word}
    (loaded : Dyn.ExeLoaded (Og.file :: fs) (0#64 :: bs) ifn false res m.memory)
    (rip : m.core.rip = BitVec.ofNat 64 threadsafeDecl.extent.va.toNat)
    (call : CallReady m exit) :
    ∃ final,
      FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
      Reaches Silmaril.X86.Open9.step m final ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exit ∧
      final.memory = m.memory ∧
      ∀ (s : Silmaril.Process.Syscall.State),
        s.exited = none → s.memory = m.memory →
        Proc.Runs Process.CLI.X86Linux.isa Env.linux ⟨m.core, s⟩ [] ⟨final.core, s⟩ := by
  have hcode : ElfBind.CodeAt Og.file
      (threadsafeObj.region.base + threadsafeObj.entryOffset) threadsafeObj.body := by
    simpa [threadsafeObj, Elf.TranslationRecord.pureObject, FunctionObject.body] using
      threadsafe_codeAt
  have hfits : (0#64 : Word).toNat + threadsafeObj.region.base + threadsafeObj.entryOffset +
      threadsafeObj.body.length < 2 ^ 47 := by
    decide
  have hrip' : m.core.rip = 0#64 + BitVec.ofNat 64
      (threadsafeObj.region.base + threadsafeObj.entryOffset) := by
    simpa [threadsafeObj, Elf.TranslationRecord.pureObject] using rip
  have hmapped : EntryMapped threadsafeObj (0#64 : Word).toNat m :=
    entryMapped_of_exeLoaded hcode og_placement_zero og_eager_relocs loaded hfits hrip'
  have htrace := check_sound threadsafe_prog_checks hmapped call
  refine ⟨threadsafeProg.final m exit, htrace, (firstReturn_to_open9 htrace).1, ?_, rfl, rfl, ?_⟩
  · simp [threadsafeProg, Program.final, finish, finishRegisters, Program.eval, Init.eval, evalOps,
      Silmaril.X86.State.read, Silmaril.X86.State.write]
  · intro s hrun hmem
    have hcli := firstReturn_to_cli Env.linux_memoryLens hrun hmem htrace
    have hself : Env.linux.withMemory s (threadsafeProg.final m exit).memory = s := by
      change Env.linux.withMemory s m.memory = s
      rw [← hmem]
      exact Env.linux_memoryLens.withMemory_self s
    rw [hself] at hcli
    exact hcli

theorem og_get4_of_exeLoaded {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState} {exit : Word}
    (loaded : Dyn.ExeLoaded (Og.file :: fs) (0#64 :: bs) ifn false res m.memory)
    (entered : Silmaril.X86.BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 Og.get4.address) exit) :
    Silmaril.X86.BufferLeaf.Effect .get4 (0#64 + BitVec.ofNat 64 Og.get4.address) Og.get4.code m exit :=
  og_get4.execute_of_exeLoaded og_placement_zero og_eager_relocs loaded entered

theorem og_put4_of_exeLoaded {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState} {exit : Word}
    (loaded : Dyn.ExeLoaded (Og.file :: fs) (0#64 :: bs) ifn false res m.memory)
    (entered : Silmaril.X86.BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 Og.put4.address) exit) :
    Silmaril.X86.BufferLeaf.Effect .put4 (0#64 + BitVec.ofNat 64 Og.put4.address) Og.put4.code m exit :=
  og_put4.execute_of_exeLoaded og_placement_zero og_eager_relocs loaded entered

end Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam
