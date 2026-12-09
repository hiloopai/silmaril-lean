module

public import Silmaril.Elf.Corpus.SqliteLeafSeam.Thms
import Silmaril.X86.PureLeaf.Thms

/-! # Regressions, assumption-failure checks, and axiom audit for `SqliteLeafSeam`

Positive check: a concrete inhabited `MState` and `Syscall.State` for the
syntactic `SqliteAssembly.returnOne` certificate executes through `FirstReturn`,
`Open9.Reaches`, and `CLI.X86Linux.Proc.Runs`.

Negative / out-of-scope checks:
1. Readable-only (non-executable) code fails `Region.LoadedIn` and `EntryMapped`.
2. Misaligned `RSP` (`rsp % 16 ≠ 8`) fails `CallReady`.
3. Non-readable return slot fails `CallReady`.
4. A loader relocation inside a read-only `PT_LOAD` fails `Exe.avoidsRo`.
5. W^X alone does not imply code immutability across memory transitions: two
   memories can both satisfy W^X while remapping/replacing the code bytes.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLeafSeam.Checks

open Silmaril.Elf
open Silmaril.Elf.Corpus.SqliteAssembly (returnOne)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory Region Permissions)
open Silmaril.Process.CLI
open Silmaril.X86 (MState State Word Byte)
open Silmaril.X86.PureLeaf

def codeBase : Nat := 0x1000
def stackSlot : Nat := 0x2008
def exitAddr : Word := 0x3000#64

def concreteMemory : Memory where
  regions := [
    ⟨codeBase, returnOne.bytes.length, ⟨true, false, true⟩⟩,
    ⟨stackSlot, 8, ⟨true, true, false⟩⟩
  ]
  bytes := Memory.install (Memory.install ∅ codeBase returnOne.bytes)
    stackSlot (encodeWords [exitAddr])

def concreteCore : State :=
  { ({ regs := fun _ => 0, rip := BitVec.ofNat 64 codeBase,
       flags := ⟨some false, some false, some false, some false, some false, some false⟩ } : State)
      with regs := fun r => if r = .rsp then BitVec.ofNat 64 stackSlot else 0 }

def concreteMState : MState := ⟨concreteCore, concreteMemory⟩

/-- Positive inhabitation: `EntryMapped` and `CallReady` both hold on a concrete
disjoint code + stack memory, so `returnOne_cli_linux` is non-vacuous. -/
theorem concrete_returnOne_cli_linux :
    let s : Silmaril.Process.Syscall.State := ⟨concreteMemory, fun _ => none, none⟩
    ∃ final : MState,
      Proc.Runs Process.CLI.X86Linux.isa Env.linux ⟨concreteMState.core, s⟩ [] ⟨final.core, s⟩ ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exitAddr ∧
      final.memory = concreteMemory := by
  have hcodePerm : concreteMemory.Permitted .execute codeBase returnOne.bytes.length := by
    decide +kernel
  have hfetch : concreteMemory.fetchBytes codeBase returnOne.bytes.length = some returnOne.bytes := by
    apply Memory.readWith_eq concreteMemory .execute codeBase returnOne.bytes hcodePerm
    intro idx hidx
    have hlen : returnOne.bytes.length = 6 := by decide +kernel
    have hstackLen : (encodeWords [exitAddr]).length = 8 := by decide +kernel
    have hout : codeBase + idx < stackSlot ∨ stackSlot + (encodeWords [exitAddr]).length ≤ codeBase + idx := by
      left; simp only [codeBase, stackSlot]; omega
    change (Memory.install (Memory.install ∅ codeBase returnOne.bytes)
      stackSlot (encodeWords [exitAddr])).get? (codeBase + idx) = some returnOne.bytes[idx]
    rw [Memory.install_outside _ _ _ _ hout, Memory.install_get _ _ _ idx hidx]
  have hmapped : EntryMapped returnOne.functionObject codeBase concreteMState :=
    ⟨by decide, rfl,
      Silmaril.X86.Decompile.Region.loadedIn_of_fetchBytes (by decide) hfetch⟩
  have hstackPerm : concreteMemory.Permitted .read stackSlot (encodeWords [exitAddr]).length := by
    decide +kernel
  have hretSlot : concreteMemory.readBytes stackSlot 8 = some (encodeWords [exitAddr]) := by
    have hread : concreteMemory.readBytes stackSlot (encodeWords [exitAddr]).length =
        some (encodeWords [exitAddr]) := by
      apply Memory.readWith_eq concreteMemory .read stackSlot (encodeWords [exitAddr]) hstackPerm
      intro idx hidx
      exact Memory.install_get _ stackSlot (encodeWords [exitAddr]) idx hidx
    simpa [encodeWords] using hread
  have hcall : CallReady concreteMState exitAddr :=
    ⟨by decide, by decide, by decide, hretSlot⟩
  exact returnOne_cli_linux (s := ⟨concreteMemory, fun _ => none, none⟩) rfl rfl hmapped hcall

/-! ## Assumption-failure and out-of-scope regressions -/

/-- 1. Readable but non-executable code fails `Region.LoadedIn` (and thus `EntryMapped`). -/
def nonExecMemory : Memory where
  regions := [⟨codeBase, returnOne.bytes.length, ⟨true, false, false⟩⟩]
  bytes := Memory.install ∅ codeBase returnOne.bytes

theorem nonExec_reads_bytes :
    nonExecMemory.readBytes codeBase returnOne.bytes.length = some returnOne.bytes := by
  have hperm : nonExecMemory.Permitted .read codeBase returnOne.bytes.length := by decide +kernel
  apply Memory.readWith_eq nonExecMemory .read codeBase returnOne.bytes hperm
  intro idx hidx
  exact Memory.install_get _ codeBase returnOne.bytes idx hidx

theorem nonExec_fails_loadedIn :
    ¬ (returnOne.functionObject.atBias codeBase).LoadedIn nonExecMemory := by
  intro hloaded
  have hfetch := hloaded 0 returnOne.bytes.length (by decide)
  have hperm : nonExecMemory.checkSpan .execute codeBase returnOne.bytes.length = false := by
    decide +kernel
  have hnone : nonExecMemory.fetchBytes codeBase returnOne.bytes.length = none := by
    simp [Memory.fetchBytes, Memory.readWith, hperm]
  simp [FunctionObject.atBias, Silmaril.X86.Assembly.Body.Literal.functionObject] at hfetch
  rw [hnone] at hfetch
  cases hfetch

/-- 2. Misaligned `RSP` (`rsp % 16 = 0 ≠ 8`) fails `CallReady`. -/
def misalignedMState : MState :=
  ⟨{ concreteCore with regs := fun r => if r = .rsp then 0x2000#64 else 0 }, concreteMemory⟩

theorem misaligned_rsp_fails_callReady : ¬ CallReady misalignedMState exitAddr := by
  intro hcall
  have halign := hcall.aligned
  revert halign
  decide

/-- 3. A non-readable return slot fails `CallReady` even with valid alignment. -/
def unreadableStackMemory : Memory where
  regions := [
    ⟨codeBase, returnOne.bytes.length, ⟨true, false, true⟩⟩,
    ⟨stackSlot, 8, ⟨false, true, false⟩⟩
  ]
  bytes := concreteMemory.bytes

theorem unreadable_slot_fails_callReady :
    ¬ CallReady ⟨concreteCore, unreadableStackMemory⟩ exitAddr := by
  intro hcall
  have hslot := hcall.returnSlot
  have hperm : unreadableStackMemory.checkSpan .read stackSlot 8 = false := by decide +kernel
  have hnone : unreadableStackMemory.readBytes stackSlot 8 = none := by
    simp [Memory.readBytes, Memory.readWith, hperm]
  change unreadableStackMemory.readBytes stackSlot 8 = some (encodeWords [exitAddr]) at hslot
  rw [hnone] at hslot
  cases hslot

/-- 4. A relocation write landing inside a read-only executable `PT_LOAD`
fails `Exe.avoidsRo`, while a write in a separate writable segment passes. -/
def samplePhdrs : List Silmaril.Elf.Link.DynElf.Elf.Phdr := [
  ⟨1, 5, 0x1000, 0x1000, 0x1000, 0x1000⟩, -- PT_LOAD, PF_R | PF_X (read-only executable)
  ⟨1, 6, 0x2000, 0x2000, 0x1000, 0x1000⟩  -- PT_LOAD, PF_R | PF_W (writable data/GOT)
]

theorem textrel_fails_avoidsRo : Exe.avoidsRo samplePhdrs 0x1008 = false := by decide +kernel
theorem gotrel_passes_avoidsRo : Exe.avoidsRo samplePhdrs 0x2008 = true := by decide +kernel

/-- 5. W^X alone does not imply code immutability across memory transitions:
both `memBefore` and `memRemapped` satisfy W^X (`!(write && execute)` on every
region), yet remapping/replacing the bytes at `codeBase` invalidates `LoadedIn`. -/
def MemoryWX (mem : Memory) : Prop :=
  ∀ r ∈ mem.regions, !(r.permissions.write && r.permissions.execute) = true

def mutatedBytes : List Byte := [0xb8, 2, 0, 0, 0, 0xc3]

def memBefore : Memory :=
  (returnOne.functionObject.atBias codeBase).load

def memRemapped : Memory :=
  (⟨codeBase, mutatedBytes⟩ : Silmaril.X86.Decompile.Region).load

theorem wx_does_not_prevent_remapping :
    MemoryWX memBefore ∧ MemoryWX memRemapped ∧
    (returnOne.functionObject.atBias codeBase).LoadedIn memBefore ∧
    ¬ (returnOne.functionObject.atBias codeBase).LoadedIn memRemapped := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp [memBefore, Silmaril.X86.Decompile.Region.load] at hr
    subst hr
    rfl
  · intro r hr
    simp [memRemapped, Silmaril.X86.Decompile.Region.load] at hr
    subst hr
    rfl
  · exact Silmaril.X86.Decompile.Region.loadedIn_load _ (by decide)
  · intro hloaded
    have hmutLoaded : (⟨codeBase, mutatedBytes⟩ : Silmaril.X86.Decompile.Region).LoadedIn memRemapped :=
      Silmaril.X86.Decompile.Region.loadedIn_load _ (by decide)
    have hmut := hmutLoaded 0 mutatedBytes.length (by decide)
    have hfetch := hloaded 0 returnOne.bytes.length (by decide)
    have hlen : returnOne.bytes.length = mutatedBytes.length := by decide +kernel
    simp only [FunctionObject.atBias, Silmaril.X86.Assembly.Body.Literal.functionObject,
      Nat.add_zero, List.drop_zero] at hfetch
    simp only [Nat.add_zero, List.drop_zero, List.take_length] at hmut
    rw [hlen, hmut] at hfetch
    have heq : mutatedBytes = returnOne.bytes := Option.some.inj hfetch
    have hne : mutatedBytes ≠ returnOne.bytes := by decide +kernel
    exact hne heq

end Silmaril.Elf.Corpus.SqliteLeafSeam.Checks

#print axioms Silmaril.X86.Decompile.Region.loadedIn_of_fetchBytes
#print axioms Silmaril.X86.PureLeaf.FirstReturn.returns
#print axioms Silmaril.Elf.BufferLeaf.Layout.bindObject_of_exeLoaded
#print axioms Silmaril.Elf.BufferLeaf.Verified.execute_of_exeLoaded
#print axioms Silmaril.Elf.Corpus.SqliteTranslationRecord.threadsafe_codeAt
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.entryMapped_of_roLoaded
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.entryMapped_of_exeLoaded
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.firstReturn_to_open9
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.firstReturn_to_cli
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.returnOne_cli_linux
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.og_threadsafe_of_exeLoaded
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.og_get4_of_exeLoaded
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.og_put4_of_exeLoaded
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.Checks.concrete_returnOne_cli_linux
#print axioms Silmaril.Elf.Corpus.SqliteLeafSeam.Checks.wx_does_not_prevent_remapping
