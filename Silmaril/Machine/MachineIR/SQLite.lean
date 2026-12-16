module

public import Silmaril.Machine.MachineIR.External.Defs
public import Silmaril.Machine.MachineIR.Rewrite.Thms
public import Silmaril.Machine.Region.X86.SqliteStrLength.Defs

/-! Hand-written candidate summaries for two complete symbol extents from
the pinned SQLite 3.54.1 ELF. VAs are relative to the ELF load bias. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.SQLite
open Silmaril.X86 (Word Byte)

/-- PLT entries at zero load bias in the pinned ELF. This identifies sites
only. It entails no assertion about runtime symbol resolution. -/
def plt : List (Word × External.Symbol) :=
  [(0xf620, .malloc), (0xf6f0, .realloc), (0xf080, .free),
   (0xfa00, .attrInit), (0xf260, .attrType), (0xfaa0, .attrDestroy),
   (0xfa70, .init), (0xfae0, .lock), (0xf3b0, .trylock), (0xf5c0, .unlock), (0xf250, .destroy),
   (0xf740, .create), (0xfa10, .join),
   (0xf4f0, .memcpy), (0xf790, .memmove), (0xf310, .memset), (0xf420, .memcmp), (0xf210, .strlen)]

def lengthTest : Table :=
  [(0x10060, ⟨[0x31, 0xc0], .bir {
    stmts := []
    regs := [(.rax, .zext 32 (.alu 32 .xor (.reg .rax) (.reg .rax)))]
    flags := .alu 32 .xor (.reg .rax) (.reg .rax)
    rip := .add .rip (.imm 2) }⟩),
   (0x10062, ⟨[0x48, 0x85, 0xff], .bir {
    stmts := [], regs := []
    flags := .test 64 (.reg .rdi) (.reg .rdi)
    rip := .add .rip (.imm 3) }⟩),
   (0x10065, ⟨[0x74, 0x03], .bir {
    stmts := [.cond .e .entry], regs := [], flags := .entry
    rip := .sel (.v 0) (.add .rip (.imm 5)) (.add .rip (.imm 2)) }⟩),
   (0x10067, ⟨[0x8b, 0x47, 0x18], .bir {
    stmts := [.load 4 (.add (.reg .rdi) (.imm 24))]
    regs := [(.rax, .zext 32 (.v 0))]
    flags := .entry, rip := .add .rip (.imm 3) }⟩),
   (0x1006a, ⟨[0xc3], .bir {
    stmts := [.pop (.reg .rsp)]
    regs := [(.rsp, .add (.reg .rsp) (.imm 8))]
    flags := .entry, rip := .v 0 }⟩)]

theorem length_bytes :
    lengthTest.flatMap (fun r => r.2.bytes) = Silmaril.Machine.Region.X86.SqliteStrLength.code := rfl

theorem length_legacy : legacyTable lengthTest = true := by decide +kernel

theorem length_valid : wellFormed lengthTest = true := by decide +kernel

/-- Fold the first XOR to zero while retaining its flag update. -/
def clearEax : Op := .bir {
  stmts := [], regs := [(.rax, .imm 0)]
  flags := .alu 32 .xor (.reg .rax) (.reg .rax)
  rip := .add .rip (.imm 2) }

theorem clearEax_eq :
    clearEax.eval = (lengthTest[0]'(by decide)).2.op.eval :=
  Rewrite.check_sound (by decide +kernel)

/-- pthreadMutexEnter, a tail jump. No lock ownership is inferred at the PLT. -/
def mutexEnter : Row :=
  ⟨[0xe9, 0x4b, 0xa5, 0xff, 0xff], .bir {
    stmts := [], regs := [], flags := .entry, rip := .add .rip (.imm 0xffffffffffffa550) }⟩

theorem mutexEnter_valid : validate mutexEnter.bytes mutexEnter.op = true := by decide +kernel

/-- Every entry state reaches the lock PLT with the same stack and arguments. -/
theorem mutexEnter_eval (bias : Word) (s : State) (pc : s.cpu.core.rip = bias + 0x15590) :
    mutexEnter.op.eval s =
      .ok { s with cpu := { s.cpu with core := { s.cpu.core with rip := bias + 0xfae0 } } } := by
  have h : s.cpu.core.rip + 0xffffffffffffa550 = bias + 0xfae0 := by rw [pc, BitVec.add_assoc]; rfl
  rw [← h]
  rfl

/-- With only the actual code mapping, the independent open machine
reaches the same PLT entry at any load bias. -/
theorem mutexEnter_fetched (bias : Word) (s : State) (pc : s.cpu.core.rip = bias + 0x15590)
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat 5 = some mutexEnter.bytes) :
    Silmaril.X86.Str9FsXN.step s.legacy = some
      ({ s with cpu := { s.cpu with core := { s.cpu.core with rip := bias + 0xfae0 } } } : State).legacy :=
  (legacy_retirement mutexEnter (by decide +kernel) loaded (mutexEnter_eval bias s pc)).1

end Silmaril.Machine.MachineIR.SQLite

namespace Silmaril.Machine.MachineIR.External
export SQLite (plt)
end Silmaril.Machine.MachineIR.External
