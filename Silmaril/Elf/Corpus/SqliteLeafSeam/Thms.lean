module

public import Silmaril.Elf.Corpus.SqliteAssembly.Checks
public import Silmaril.Elf.Corpus.SqliteBufferLeaves.Thms
public import Silmaril.Elf.Corpus.SqliteTranslationRecord.Thms
public import Silmaril.Elf.Exe.Defs
public import Silmaril.X86.PureLeaf.Contract.Defs
public import Silmaril.X86.Open9.Thms
public import Silmaril.Process.CLI.X86Linux.Silent
import Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam

/-! # ELF loader → leaf contract → Open9 / CLI Linux process seam

Bridges three previously separate layers on the same pinned SQLite 3.54.1
GCC `-Og` shared object (`SqliteBufferLeaves.Og.file`, SHA-256
`2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6`) and on the
small syntactic assembly certificate `SqliteAssembly.returnOne`:

1. `Dyn.ExeLoaded` + `Exe.NoTextRelD` + `ElfBind.Placement` + `ElfBind.CodeAt`
   → `PureLeaf.EntryMapped` (`entryMapped_of_roLoaded`, `entryMapped_of_exeLoaded`).
2. `PureLeaf.FirstReturn` → `X86.Open9.Reaches` (`firstReturn_to_open9`) and
   → `Process.CLI.X86Linux` silent process segments (`firstReturn_to_cli`).
3. Instantiated on `SqliteAssembly.returnOne` (whose syntactic certificate has
   no ELF, Open9, or Linux process imports) and on the pinned SQLite 3.54.1
   `-Og` leaves `sqlite3_threadsafe`, `sqlite3Get4byte`, and `sqlite3Put4byte`
   directly from `Dyn.ExeLoaded`.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLeafSeam

open Silmaril.Elf
open Silmaril.Elf.Link
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteAssembly (returnOne)
open Silmaril.Elf.Corpus.SqliteBufferLeaves
open Silmaril.Elf.Corpus.SqliteTranslationRecord (threadsafeDecl)
open Silmaril.Machine.Execution (Reaches)
open Silmaril.Process.CLI
open Silmaril.X86 (MState Word)
open Silmaril.X86.Link (Blob)
open Silmaril.X86.PureLeaf

/-- Derive `PureLeaf.EntryMapped` from ELF `CodeAt`, `Placement`, and `RoLoaded`. -/
theorem entryMapped_of_roLoaded {file : Blob} {f : FunctionObject} {bias : Word} {m : MState}
    (code : ElfBind.CodeAt file (f.region.base + f.entryOffset) f.body)
    (placement : ElfBind.Placement file bias)
    (loaded : ElfBind.RoLoaded file bias m.memory)
    (fits : bias.toNat + f.region.base + f.entryOffset + f.body.length < 2 ^ 47)
    (rip : m.core.rip = bias + BitVec.ofNat 64 (f.region.base + f.entryOffset)) :
    EntryMapped f bias.toNat m :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.entryMapped_of_roLoaded code placement loaded fits rip

/-- Derive `PureLeaf.EntryMapped` directly from `Dyn.ExeLoaded` and `Exe.NoTextRelD`. -/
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
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.entryMapped_of_exeLoaded
    code placement noTextRel loaded fits rip

/-- Lift a `PureLeaf.FirstReturn` trace into the default open x86 ISA (`Open9`). -/
theorem firstReturn_to_open9 {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) :
    Reaches Silmaril.X86.Open9.step m final ∧ final.core.rip = exit :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.firstReturn_to_open9 trace

/-- Lift a `PureLeaf.FirstReturn` trace into a silent CLI Linux process segment. -/
theorem firstReturn_to_cli {E : Env} (lens : E.MemoryLens) {exit : Word} {slot n : Nat}
    {m final : MState} {s : E.State}
    (running : E.exited s = none) (mem : E.memory s = m.memory)
    (trace : FirstReturn exit slot n m final) :
    Proc.Runs Process.CLI.X86Linux.isa E ⟨m.core, s⟩ [] ⟨final.core, E.withMemory s final.memory⟩ :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.firstReturn_to_cli lens running mem trace

/-- Semantic meaning for the small syntactic `returnOne` certificate on `X86.Ext`. -/
theorem returnOne_first_return {bias : Nat} {m : MState} {exit : Word}
    (mapped : EntryMapped returnOne.functionObject bias m) (call : CallReady m exit) :
    ∃ final,
      FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exit ∧
      final.memory = m.memory :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.returnOne_first_return mapped call

/-- Lift the syntactic `returnOne` certificate into `Open9`. -/
theorem returnOne_open9 {bias : Nat} {m : MState} {exit : Word}
    (mapped : EntryMapped returnOne.functionObject bias m) (call : CallReady m exit) :
    ∃ final,
      Reaches Silmaril.X86.Open9.step m final ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exit ∧
      final.memory = m.memory :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.returnOne_open9 mapped call

/-- Lift the syntactic `returnOne` certificate into a silent `CLI.X86Linux` process run. -/
theorem returnOne_cli_linux {bias : Nat} {m : MState} {exit : Word}
    {s : Silmaril.Process.Syscall.State}
    (running : s.exited = none) (mem : s.memory = m.memory)
    (mapped : EntryMapped returnOne.functionObject bias m) (call : CallReady m exit) :
    ∃ final : MState,
      Proc.Runs Process.CLI.X86Linux.isa Env.linux ⟨m.core, s⟩ [] ⟨final.core, s⟩ ∧
      final.core.read .rax = 1#64 ∧
      final.core.rip = exit ∧
      final.memory = m.memory :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.returnOne_cli_linux running mem mapped call

/-- Execute pinned SQLite 3.54.1 GCC `-Og` `sqlite3_threadsafe` directly from
`Dyn.ExeLoaded`, yielding `FirstReturn`, `Open9.Reaches`, and a silent
`CLI.X86Linux` process run preserving descriptors and memory. -/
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
        Proc.Runs Process.CLI.X86Linux.isa Env.linux ⟨m.core, s⟩ [] ⟨final.core, s⟩ :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.og_threadsafe_of_exeLoaded loaded rip call

/-- Execute pinned SQLite 3.54.1 GCC `-Og` `sqlite3Get4byte` directly from `Dyn.ExeLoaded`. -/
theorem og_get4_of_exeLoaded {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState} {exit : Word}
    (loaded : Dyn.ExeLoaded (Og.file :: fs) (0#64 :: bs) ifn false res m.memory)
    (entered : Silmaril.X86.BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 Og.get4.address) exit) :
    Silmaril.X86.BufferLeaf.Effect .get4 (0#64 + BitVec.ofNat 64 Og.get4.address) Og.get4.code m exit :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.og_get4_of_exeLoaded loaded entered

/-- Execute pinned SQLite 3.54.1 GCC `-Og` `sqlite3Put4byte` directly from `Dyn.ExeLoaded`. -/
theorem og_put4_of_exeLoaded {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState} {exit : Word}
    (loaded : Dyn.ExeLoaded (Og.file :: fs) (0#64 :: bs) ifn false res m.memory)
    (entered : Silmaril.X86.BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 Og.put4.address) exit) :
    Silmaril.X86.BufferLeaf.Effect .put4 (0#64 + BitVec.ofNat 64 Og.put4.address) Og.put4.code m exit :=
  Silmaril.Proofs.Elf.Corpus.SqliteLeafSeam.og_put4_of_exeLoaded loaded entered

end Silmaril.Elf.Corpus.SqliteLeafSeam
