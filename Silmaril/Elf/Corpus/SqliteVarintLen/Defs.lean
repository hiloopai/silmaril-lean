module

public import Silmaril.Elf.Corpus.SqliteVarintLen.Slices
public import Silmaril.X86.PureLeaf.Loop.Defs
public import Silmaril.Prelude.ShiftCount.Defs

/-! Final-ELF listings and the modeled ABI observation for sqlite3VarintLen. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteVarintLen

open Silmaril.X86
open Silmaril.X86.PureLeaf
open Listing (Entry)
open CFG (nearRet)

abbrev ins (i : Ext.Instr) : Ext9.Instr := .ext8 (.base i)

def gccCode : List Entry :=
  [⟨0, 4, ins (.shift .q .shr (.reg .rdi) (.imm 7))⟩,
   ⟨4, 5, ins (.movI32 .rax 1)⟩,
   ⟨9, 2, ins (.jcc8 .e 0x15)⟩,
   ⟨11, 5, ins (.nop 4)⟩,
   ⟨16, 3, ins (.aluI8 .d .add (.reg .rax) 1)⟩,
   ⟨19, 4, ins (.shift .q .shr (.reg .rdi) (.imm 7))⟩,
   ⟨23, 2, ins (.jcc8 .ne 0xf7)⟩,
   ⟨25, 1, nearRet⟩,
   ⟨26, 6, ins (.nop 5)⟩,
   ⟨32, 1, nearRet⟩]

def clangCode : List Entry :=
  [⟨0, 5, ins (.movI32 .rax 1)⟩,
   ⟨5, 7, ins (.aluI .q .cmp (.reg .rdi) 128)⟩,
   ⟨12, 2, ins (.jcc8 .b 0x24)⟩,
   ⟨14, 3, ins (.mov .q (.reg .rcx) .rdi)⟩,
   ⟨17, 15, ins (.nop 14)⟩,
   ⟨32, 4, ins (.shift .q .shr (.reg .rcx) (.imm 7))⟩,
   ⟨36, 2, ins (.incdec .d false (.reg .rax))⟩,
   ⟨38, 7, ins (.aluI .q .cmp (.reg .rdi) 16383)⟩,
   ⟨45, 3, ins (.mov .q (.reg .rdi) .rcx)⟩,
   ⟨48, 2, ins (.jcc8 .a 0xee)⟩,
   ⟨50, 1, nearRet⟩]

def gccScratch : List Reg := [.rax, .rdi]
def clangScratch : List Reg := [.rax, .rdi, .rcx]

theorem gcc_admits : Loop.check gccObject gccCode 16 gccScratch = true := by decide
theorem clang_admits : Loop.check clangObject clangCode 32 clangScratch = true := by decide

/-- The frame observed immediately before RET. Flags and the listed scratch
registers are body-specific. RSP is preserved up to the RET itself. -/
def Preserves (scratch : List Reg) (entry current : State) : Prop :=
  current.fsBase = entry.fsBase ∧ ∀ r, r ∉ scratch → current.read r = entry.read r

/-- The normalized u64 computation of the two linked bodies. -/
def length (v : Word) : Nat := 1 + Prelude.ShiftCount.increments 6 v.toNat

/-- Full RAX contains the i32 result, zero-extended. The only data access is the
RET load. Memory and FS base are unchanged, RIP takes the stack word and RSP
advances by eight. The input is the entire unsigned RDI word. -/
def Correct (f : FunctionObject) (scratch : List Reg) (bound : Nat)
    (spec : Word → Nat := length) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    ∃ n s, n + 1 ≤ bound ∧ Preserves scratch m.core s ∧
      s.read .rax = BitVec.ofNat 64 (spec (m.core.read .rdi)) ∧
      CFG.FirstReturn exit (m.core.read .rsp).toNat n m (finishRegisters m exit s)

end Silmaril.Elf.Corpus.SqliteVarintLen
