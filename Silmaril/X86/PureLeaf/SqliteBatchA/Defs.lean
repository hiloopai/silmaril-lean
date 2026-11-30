module

public import Silmaril.X86.Open9.Thms
public import Silmaril.X86.PureLeaf.Contract.Defs

/-! # SQLite WAL hash and exponent leaves on SysV AMD64 -/

@[expose] public section

namespace Silmaril.X86.PureLeaf.SqliteBatchA

inductive Target where
  | walNextHash | walHash | pwr10to2 | pwr2to10
  deriving DecidableEq, Repr

/-- C signed multiplication is defined precisely when the mathematical product fits. -/
def fitsInt32 (n : Int) : Prop := -2147483648 ≤ n ∧ n < 2147483648

/-- Source input domain for the pinned SQLite 3.54.1 helpers, under 32-bit
two's-complement `int`, 32-bit `u32` and arithmetic signed right shift.
For `walHash` we retain the source assertion that the page number is positive. -/
def Target.domain : Target → BitVec 32 → Prop
  | .walNextHash, x => x.toInt < 2147483647
  | .walHash, x => 0 < x.toNat
  | .pwr10to2, x => fitsInt32 (x.toInt * 108853)
  | .pwr2to10, x => fitsInt32 (x.toInt * 78913)

/-- Mathematical source value. The WAL mask equals reduction modulo 8192.
For the unsigned multiply, the intermediate reduction modulo 2^32 drops
out modulo 8192. The exponent conversions use floor division. -/
def Target.sourceValue : Target → BitVec 32 → Int
  | .walNextHash, x => (x.toInt + 1) % 8192
  | .walHash, x => ↑((x.toNat * 383) % 8192)
  | .pwr10to2, x => (x.toInt * 108853) / 32768
  | .pwr2to10, x => (x.toInt * 78913) / 262144

/-- Batch A writes EAX with a function of EDI before applying a mask or shift. -/
inductive Init where
  | addOne
  | imul (factor : BitVec 32)

inductive Finish where
  | mask
  | sar (count : BitVec 8)

structure Program where
  init : Init
  tail : Finish

def Target.program : Target → Program
  | .walNextHash => ⟨.addOne, .mask⟩
  | .walHash => ⟨.imul 383, .mask⟩
  | .pwr10to2 => ⟨.imul 108853, .sar 15⟩
  | .pwr2to10 => ⟨.imul 78913, .sar 18⟩

def Init.form : Init → Ext9.Instr × Nat
  | .addOne => (.ext8 (.base (.lea .d .rax (Ext.Mem.ofReg .rdi none 1))), 3)
  | .imul factor => (.new (.imulI .d .rax (.reg .rdi) factor), 6)

def Finish.form : Finish → Ext9.Instr × Nat
  | .mask => (.ext8 (.base (.aluA .d .and 8191)), 5)
  | .sar count => (.ext8 (.base (.shift .d .sar (.reg .rax) (.imm count))), 3)

def Init.value : Init → BitVec 32 → BitVec 32
  | .addOne, x => x + 1
  | .imul factor, x => x * factor

def Init.flags : Init → BitVec 32 → Flags → Flags
  | .addOne, _, old => old
  | .imul factor, x, _ => Ext.imulFlags x factor

def Finish.value : Finish → BitVec 32 → BitVec 32
  | .mask, x => x &&& 8191
  | .sar count, x => x.sshiftRight (count.toNat % 32)

def Finish.flags : Finish → BitVec 32 → Flags → Flags
  | .mask, x, _ => Ext.logicFlagsN (x &&& 8191)
  | .sar count, x, old => Ext.ShiftOp.sar.flags x (count.toNat % 32) old

def Program.result (p : Program) (x : BitVec 32) : BitVec 32 :=
  p.tail.value (p.init.value x)

def Program.flags (p : Program) (x : BitVec 32) (old : Flags) : Flags :=
  p.tail.flags (p.init.value x) (p.init.flags x old)

/-- Check the exact symbol body from offset zero through its last byte.
Only the register-only listings above and a final near RET are accepted. -/
def check (f : FunctionObject) (t : Target) : Bool :=
  let p := t.program
  let (i, n) := p.init.form
  let (j, k) := p.tail.form
  let bytes := f.region.bytes
  decide (f.abi = .sysv64 ∧ f.entryOffset = 0 ∧ f.relocationOffsets = []) &&
    decide (bytes.length = n + k + 1) &&
    decide (Open9.decode (bytes.take n) = some (i, n)) &&
    decide (Open9.decode ((bytes.drop n).take k) = some (j, k)) &&
    decide (Open9.decode ((bytes.drop (n + k)).take 1) = some (.ext8 (.base .ret), 1))

/-- Admissible modeled SysV AMD64 entry state at the linked symbol plus load
bias. Entry RDI contributes only its low 32 bits. The entry flags and other
register contents are unconstrained apart from RIP and the return stack slot. -/
structure Admissible (f : FunctionObject) (bias : Nat) (m : MState) (exit : Word) : Prop where
  fits : bias + f.region.base + f.region.bytes.length < 2 ^ 47
  rip : m.core.rip = BitVec.ofNat 64 (bias + f.region.base)
  loaded : Ext.Loaded m.memory (BitVec.ofNat 64 (bias + f.region.base)) f.region.bytes
  call : CallReady m exit

/-- Architectural observations in the model after the near return.
A 32-bit write to EAX zero-extends to RAX even for a negative C result. -/
structure Observation (t : Target) (m final : MState) (exit : Word) : Prop where
  result : ((final.core.read .rax).setWidth 32).toInt =
    t.sourceValue ((m.core.read .rdi).setWidth 32)
  rax : final.core.read .rax = (t.program.result ((m.core.read .rdi).setWidth 32)).setWidth 64
  rip : final.core.rip = exit
  rsp : final.core.read .rsp = m.core.read .rsp + 8
  registers : ∀ r, r ≠ .rax → r ≠ .rsp → final.core.read r = m.core.read r
  flags : final.core.flags = t.program.flags ((m.core.read .rdi).setWidth 32) m.core.flags
  fsBase : final.core.fsBase = m.core.fsBase
  memory : final.memory = m.memory

/-- The Open9 machine executes exactly three steps to its first SysV return. -/
def Correct (f : FunctionObject) (t : Target) : Prop :=
  ∀ {bias m exit}, Admissible f bias m exit → t.domain ((m.core.read .rdi).setWidth 32) →
    ∃ final, Machine.Execution.run Open9.step 3 m = some final ∧
      FnContract.FirstReturn Open9.isa m final ∧ Observation t m final exit

end Silmaril.X86.PureLeaf.SqliteBatchA
