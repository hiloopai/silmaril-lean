module

public import Length.Shape

/-! Exact operand slots, types, properties and edges of the parsed length
function. The two shift blocks share all rows except their successor. -/

@[expose] public section
namespace GhidraReplay.Length
open Veir

def scalar (op : Arith) (w : Nat) (inputs : List Nat) : Row :=
  ⟨⟨.arith op, default⟩, #[intTy w], inputs, #[]⟩

def lit (w : Nat) (x : Int) : Row :=
  ⟨⟨.arith .constant, ArithConstantProperties.int ⟨x, .signless w⟩⟩, #[intTy w], [], #[]⟩

def cmp (p : Data.LLVM.IntPred) (i j : Nat) : Row :=
  ⟨⟨.arith .cmpi, IcmpProperties.mk p⟩, #[intTy 1], [i, j], #[]⟩

def pop (w i : Nat) : Row :=
  ⟨⟨.llvm .intr__ctpop, ()⟩, #[intTy w], [i], #[]⟩

def jump (b : BlockPtr) (inputs : List Nat) : Row :=
  ⟨⟨.cf .br, ()⟩, #[], inputs, #[b]⟩

def regs : List Nat := [0, 1, 2, 3, 4, 5, 6]

def branch (cond : Nat) (yes no : BlockPtr) : Row :=
  let props : CondBrProperties := ⟨⟨.signless 32, #[]⟩, ⟨.signless 32, #[1, 7, 7]⟩⟩
  ⟨⟨.cf .cond_br, props⟩, #[], cond :: regs ++ regs, #[yes, no]⟩

def ret : Row := ⟨⟨.func .return, ()⟩, #[], regs, #[]⟩

/-- UTF-8 symbol `pcode`, seven arguments and seven results. -/
def functionKind : OpKind OpCode :=
  let attrs := (widths.map (fun w => Attribute.integerType (.signless w))).toArray
  ⟨.func .func, FuncFuncProperties.mk ⟨⟨#[112, 99, 111, 100, 101]⟩⟩ ⟨attrs, attrs, false⟩ ⟨#[]⟩⟩

def pcs : List Nat := [0, 4, 9, 11, 16, 19, 23, 25, 26, 32]

def label : Nat → BlockPtr
  | 0 => ⟨4⟩
  | 4 => ⟨68⟩
  | 9 => ⟨71⟩
  | 11 => ⟨76⟩
  | 16 => ⟨81⟩
  | 19 => ⟨120⟩
  | 23 => ⟨185⟩
  | 25 => ⟨191⟩
  | 26 => ⟨194⟩
  | 32 => ⟨75⟩
  | _ => ⟨0⟩

def shift (dest : BlockPtr) : List Row := [
  lit 32 7,
  lit 32 63,
  scalar .andi 32 [7, 8],
  lit 32 64,
  cmp .ult 9 10,
  lit 64 0,
  scalar .extui 64 [9],
  scalar .select 64 [11, 13, 12],
  scalar .shrui 64 [0, 14],
  scalar .select 64 [11, 15, 12],
  lit 32 0,
  cmp .ne 9 17,
  scalar .extui 8 [18],
  lit 32 1,
  scalar .subi 32 [9, 20],
  cmp .ult 21 10,
  scalar .extui 64 [21],
  scalar .select 64 [22, 23, 12],
  scalar .shrui 64 [0, 24],
  scalar .select 64 [22, 25, 12],
  lit 64 1,
  scalar .andi 64 [26, 27],
  cmp .ne 28 12,
  scalar .extui 8 [29],
  lit 8 1,
  scalar .xori 8 [19, 31],
  scalar .andi 8 [32, 2],
  scalar .andi 8 [19, 30],
  scalar .ori 8 [33, 34],
  cmp .eq 9 20,
  scalar .extui 8 [36],
  cmp .slt 0 12,
  scalar .extui 8 [38],
  scalar .xori 8 [37, 31],
  scalar .andi 8 [40, 3],
  scalar .andi 8 [37, 39],
  scalar .ori 8 [41, 42],
  cmp .ne 9 17,
  scalar .extui 8 [44],
  cmp .slt 16 12,
  scalar .extui 8 [46],
  scalar .xori 8 [45, 31],
  scalar .andi 8 [48, 4],
  scalar .andi 8 [45, 47],
  scalar .ori 8 [49, 50],
  cmp .eq 16 12,
  scalar .extui 8 [52],
  scalar .xori 8 [45, 31],
  scalar .andi 8 [54, 6],
  scalar .andi 8 [45, 53],
  scalar .ori 8 [55, 56],
  lit 64 255,
  scalar .andi 64 [16, 58],
  pop 64 59,
  scalar .trunci 8 [60],
  scalar .andi 8 [61, 31],
  lit 8 0,
  cmp .eq 62 63,
  scalar .extui 8 [64],
  scalar .xori 8 [45, 31],
  scalar .andi 8 [66, 5],
  scalar .andi 8 [45, 65],
  scalar .ori 8 [67, 68],
  jump dest [16, 1, 35, 43, 51, 69, 57]
]

def pc4 : List Row := [
  lit 64 1,
  jump (label 9) [0, 7, 2, 3, 4, 5, 6]
]

def pc9 : List Row := [
  lit 8 0,
  cmp .ne 6 7,
  branch 8 (label 32) (label 11)
]

def padding (dest : BlockPtr) : List Row := [
  lit 64 1,
  scalar .muli 64 [1, 7],
  scalar .addi 64 [1, 8],
  jump dest [0, 1, 2, 3, 4, 5, 6]
]

def pc16 : List Row := [
  scalar .trunci 32 [1],
  lit 32 1,
  scalar .addi 32 [7, 8],
  cmp .ult 9 7,
  scalar .extui 8 [10],
  scalar .trunci 32 [1],
  scalar .addi 32 [12, 8],
  scalar .xori 32 [12, 13],
  scalar .xori 32 [8, 13],
  scalar .andi 32 [14, 15],
  lit 32 0,
  cmp .slt 16 17,
  scalar .extui 8 [18],
  scalar .trunci 32 [1],
  scalar .addi 32 [20, 8],
  lit 64 (-4294967296),
  scalar .andi 64 [1, 22],
  scalar .extui 64 [21],
  scalar .ori 64 [23, 24],
  scalar .trunci 32 [25],
  scalar .extui 64 [26],
  scalar .trunci 32 [27],
  cmp .slt 28 17,
  scalar .extui 8 [29],
  scalar .trunci 32 [27],
  cmp .eq 31 17,
  scalar .extui 8 [32],
  scalar .trunci 32 [27],
  lit 32 255,
  scalar .andi 32 [34, 35],
  pop 32 36,
  scalar .trunci 8 [37],
  lit 8 1,
  scalar .andi 8 [38, 39],
  lit 8 0,
  cmp .eq 40 41,
  scalar .extui 8 [42],
  jump (label 19) [0, 27, 11, 19, 30, 43, 33]
]

def pc23 : List Row := [
  lit 8 1,
  scalar .xori 8 [6, 7],
  lit 8 0,
  cmp .ne 8 9,
  branch 10 (label 16) (label 25)
]

structure Packet where
  start : Nat
  last : Nat
  rows : List Row

def packet : Nat → Packet
  | 0 => ⟨5, 69, shift (label 4)⟩
  | 4 => ⟨70, 72, pc4⟩
  | 9 => ⟨73, 77, pc9⟩
  | 11 => ⟨78, 82, padding (label 16)⟩
  | 16 => ⟨83, 121, pc16⟩
  | 19 => ⟨122, 186, shift (label 23)⟩
  | 23 => ⟨187, 192, pc23⟩
  | 25 => ⟨193, 193, [ret]⟩
  | 26 => ⟨195, 198, padding (label 32)⟩
  | 32 => ⟨199, 199, [ret]⟩
  | _ => ⟨0, 0, []⟩

def ops (pc : Nat) : List OpView :=
  let p := packet pc
  expectedOps (label pc) p.start p.last 0 p.rows

def expectedBlock (pc : Nat) : BlockView :=
  let p := packet pc
  let next := (pcs[pcs.idxOf pc + 1]?).map label
  ⟨label pc, abi, first p.start p.last 0 p.rows, next, (ops pc).map some⟩

def expected : Image :=
  ⟨some ⟨⟨200⟩, functionKind, #[], #[], #[], none, 1, ⟨#[]⟩⟩,
    some ⟨3⟩, some (label 0), pcs.map fun pc => some (expectedBlock pc)⟩

/-- Read bounds, function signature, block order, all SSA dependencies
and every edge from the same context passed to VeIR's interpreter. -/
def inspect (c : IRContext OpCode) (fn : OperationPtr) : Image :=
  let body := if fn.InBounds c ∧ fn.getNumRegions! c = 1 then some (fn.getRegion! c 0) else none
  let entry := body.bind fun region => if region.InBounds c then region.getFirstBlock! c else none
  ⟨readOp c fn, body, entry, pcs.map fun pc => readBlock c (label pc) (ops pc)⟩

end GhidraReplay.Length
