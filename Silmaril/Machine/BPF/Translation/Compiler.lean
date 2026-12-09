module

public import Silmaril.Machine.BPF.ISA.Types

/-! Forward cBPF lowering. R0 holds A, R7 holds X, R8 is temporary and
R9 preserves the supplied packet length. The target uses only single-slot core instructions. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Translation
open ISA

variable {H K : Type}

def register : ISA.Classic.Register → Reg
  | .a => 0
  | .x => 7

def operand : ISA.Classic.Source → ISA.Extended.Source
  | .k k => .imm k
  | .x => .reg 7

def arithmetic : ISA.Classic.Alu → ISA.Extended.Alu
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .or => .or
  | .and => .and
  | .lsh => .lsh
  | .rsh => .rsh
  | .mod => .mod
  | .xor => .xor

def condition : ISA.Classic.Cond → ISA.Extended.Cond
  | .eq => .eq
  | .gt => .gt
  | .ge => .ge
  | .set => .set

def mov (r : Reg) (s : ISA.Extended.Source) : ISA.Extended.Core :=
  .alu .w32 .mov r s

def prologue : List ISA.Extended.Core :=
  [mov 9 (.reg 1), mov 0 (.imm 0), mov 7 (.imm 0)]

/-- M[0] through M[15] occupy the words at FP-4 through FP-64. -/
def scratchOffset (k : Imm) : Off := -BitVec.ofNat 16 (4 * (k.toNat + 1))

def guarded (op : ISA.Classic.Alu) (src : ISA.Classic.Source) : Bool :=
  (op == .div || op == .mod) && src == .x

/-- `span n` counts slots for the next `n` source instructions.
The true arm skips the JA for the false arm. -/
def lower (span : Nat → Nat) : ISA.Classic.Insn → List ISA.Extended.Core
  | .loadImm r k => [mov (register r) (.imm k)]
  | .loadLen r => [mov (register r) (.reg 9)]
  | .loadMem r k => [.load .w (register r) 10 (scratchOffset k)]
  | .store r k => [.store .w 10 (scratchOffset k) (.reg (register r))]
  | .loadAbs size k => [.loadAbs size k]
  | .loadInd size k => [.loadInd size 7 k]
  | .loadMsh k =>
    [mov 8 (.reg 0), .loadAbs .b k, .alu .w32 .and 0 (.imm 15),
     .alu .w32 .lsh 0 (.imm 2), mov 7 (.reg 0), mov 0 (.reg 8)]
  | .alu op src =>
    let i := ISA.Extended.Core.alu .w32 (arithmetic op) 0 (operand src)
    if guarded op src then
      [.jump .w32 .ne 7 (.imm 0) 2, mov 0 (.imm 0), .exit, i]
    else [i]
  | .neg => [.neg .w32 0]
  | .ja k => [.ja (BitVec.ofNat 16 (span k.toNat))]
  | .jump op src jt jf =>
    [.jump .w32 (condition op) 0 (operand src) (BitVec.ofNat 16 (span jt.toNat + 1)),
     .ja (BitVec.ofNat 16 (span jf.toNat))]
  | .retK k => [mov 0 (.imm k), .exit]
  | .retA => [.exit]
  | .tax => [mov 7 (.reg 0)]
  | .txa => [mov 0 (.reg 7)]

abbrev Blocks := List (List ISA.Extended.Core)

def span (bs : Blocks) (n : Nat) : Nat := ((bs.take n).map List.length).sum

/-- Compute each block once, from the end towards the start. -/
def blocks : List ISA.Classic.Insn → Blocks
  | [] => []
  | i :: is =>
    let tail := blocks is
    lower (span tail) i :: tail

/-- Index of the first target slot for source instruction `pc`. -/
def label (p : List ISA.Classic.Insn) (pc : Nat) : Nat :=
  prologue.length + span (blocks p) pc

def emit (p : List ISA.Classic.Insn) : List (ISA.Extended.Insn H K) :=
  (prologue ++ (blocks p).flatten).map .core

end Silmaril.Machine.BPF.Translation
