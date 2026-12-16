module

public import Silmaril.Machine.SQLiteSIMD.Defs

/-! Three consecutive instructions from unixShmLock in the pinned SQLite
shared object. The address of the first instruction is 0x26fcd plus load bias. -/

@[expose] public section
namespace Silmaril.Machine.SQLiteSIMD.Shm
open MachineIR
open Silmaril.X86 (Word)

def shuffle : Row :=
  ⟨[0xf2, 0x0f, 0x70, 0xc3, 0x00], .prim (.packed (.pshuf .lw .xmm0 (.reg .xmm3) 0)) 5⟩

def mask : Row :=
  ⟨[0x66, 0x0f, 0xdb, 0xd0], .prim (.sse2 (.binop (.logic .and) .xmm2 (.reg .xmm0))) 4⟩

def store : Row :=
  ⟨[0x66, 0x41, 0x0f, 0x7e, 0x55, 0x12],
    .prim (.simd (.movFromX .d (.mem (.ofReg .r13 none 0x12)) .xmm2)) 6⟩

def table (pc : Word) : Table := [(pc, shuffle), (pc + 5, mask), (pc + 5 + 4, store)]

/-- Only the initial code memory is needed. The first two writes are to
XMM registers. No data permission or separation hypothesis is required. -/
def Loaded (code : Code) (s : State) : Prop :=
  ∀ pc row, (pc, row) ∈ table s.cpu.core.rip →
    code pc = some row ∧
      ∃ i, fetch { s with cpu := { s.cpu with core := { s.cpu.core with rip := pc } } } =
        .ok (i, row.bytes)

/-- XMM3's low word is applied independently to two adjacent 16-bit masks. -/
def payload (s : State) : BitVec 32 :=
  let w := (s.cpu.xmm .xmm3).extractLsb' 0 16
  (s.cpu.xmm .xmm2).setWidth 32 &&& (w ++ w)

def shuffled (s : State) : BitVec 128 :=
  X86.Features.SsePacked.ShufKind.lw.eval 0 (s.cpu.xmm .xmm3)

def afterShuffle (s : State) : State :=
  (Write.xmm .xmm0 (shuffled s)).commit s 5

def afterMask (s : State) : State :=
  (Write.xmm .xmm2 (s.cpu.xmm .xmm2 &&& shuffled s)).commit (afterShuffle s) 4

/-- The complete result of the slice, including the failed store. -/
def result (s : State) : Result :=
  match X86.Ext.storeN s.memory (s.cpu.core.read .r13 + 0x12) 4 ((payload s).setWidth 64) with
  | none => .error .memory
  | some m => .ok ((Write.memory m).commit (afterMask s) 6)

end Silmaril.Machine.SQLiteSIMD.Shm
