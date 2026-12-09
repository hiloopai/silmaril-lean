module

public import Silmaril.Machine.BPF.ISA.Extended

/-! Decode by instruction class. Dispatch constructs a *candidate* which is
accepted only after structural checks and exact comparison with the input.
This last check enforces zero unused fields, including wide-slot padding. -/

@[expose] public section
namespace Silmaril.Machine.BPF.ISA.Extended
namespace Dispatch

def source (r : Raw) : Source :=
  if r.code.toNat % 16 < 8 then .imm r.imm else .reg r.src

def aluOf (off : Off) : Nat → Option Alu
  | 0 => some .add | 1 => some .sub | 2 => some .mul
  | 3 => some (if off == 1 then .sdiv else .div)
  | 4 => some .or | 5 => some .and | 6 => some .lsh | 7 => some .rsh
  | 9 => some (if off == 1 then .smod else .mod)
  | 10 => some .xor | 11 => some .mov | 12 => some .arsh | _ => none

def sxOf : Nat → Option SmallSize
  | 8 => some .b | 16 => some .h | 32 => some .w | _ => none

def swapOf : Nat → Option SwapWidth
  | 16 => some .w16 | 32 => some .w32 | 64 => some .w64 | _ => none

def alu (w : Width) (r : Raw) : Option Core :=
  let op := r.code.toNat / 16
  if op == 8 then some (.neg w r.dst)
  else if op == 11 && r.off != 0 then
    (sxOf r.off.toNat).map (.movsx w · r.dst r.src)
  else if op == 13 then
    let kind := if w == .w64 then Swap.bswap else if r.code == 0xd4 then .le else .be
    (swapOf r.imm.toNat).map (.swap kind · r.dst)
  else (aluOf r.off op).map (.alu w · r.dst (source r))

def condOf : Nat → Option Cond
  | 1 => some .eq | 2 => some .gt | 3 => some .ge | 4 => some .set
  | 5 => some .ne | 6 => some .sgt | 7 => some .sge
  | 10 => some .lt | 11 => some .le | 12 => some .slt | 13 => some .sle | _ => none

def jump (w : Width) (r : Raw) : Option Concrete :=
  match r.code.toNat / 16 with
  | 0 => some (.core (if w == .w32 then .ja32 r.imm else .ja r.off))
  | 8 => match r.src.toNat with
    | 0 => some (.helper r.imm)
    | 1 => some (.core (.localCall r.imm))
    | 2 => some (.kfunc ⟨r.imm, r.off⟩)
    | _ => none
  | 9 => some (.core .exit)
  | n => (condOf n).map fun op => .core (.jump w op r.dst (source r) r.off)

def atomicOf : Nat → Option Atomic
  | 0x00 => some (.add false) | 0x01 => some (.add true)
  | 0x40 => some (.or false) | 0x41 => some (.or true)
  | 0x50 => some (.and false) | 0x51 => some (.and true)
  | 0xa0 => some (.xor false) | 0xa1 => some (.xor true)
  | 0xe1 => some .xchg | 0xf1 => some .cmpxchg | _ => none

def sizeFrom : Nat → Size
  | 0 => .w | 1 => .h | 2 => .b | _ => .dw

def smallOf : Nat → Option SmallSize
  | 0 => some .w | 1 => some .h | 2 => some .b | _ => none

def memory (r : Raw) : Option Core :=
  let n := r.code.toNat
  let z := n / 8 % 4
  match n / 32, n % 8 with
  | 1, 0 => (smallOf z).map (.loadAbs · r.imm)
  | 2, 0 => (smallOf z).map (.loadInd · r.src r.imm)
  | 3, 1 => some (.load (sizeFrom z) r.dst r.src r.off)
  | 3, 2 => some (.store (sizeFrom z) r.dst r.off (.imm r.imm))
  | 3, 3 => some (.store (sizeFrom z) r.dst r.off (.reg r.src))
  | 4, 1 => (smallOf z).map (.loadSigned · r.dst r.src r.off)
  | 6, 3 =>
    let w := if z == 0 then Width.w32 else .w64
    (atomicOf r.imm.toNat).map (.atomic w · r.dst r.src r.off)
  | _, _ => none

def wide (lo hi : Imm) : Nat → Option Wide
  | 0 => some (.literal (Wire.join .little (lo, hi)))
  | 1 => some (.mapFd lo)
  | 2 => some (.mapValue lo hi)
  | 3 => some (.variableAddr lo)
  | 4 => some (.codeAddr lo)
  | 5 => some (.mapIdx lo)
  | 6 => some (.mapIdxValue lo hi)
  | _ => none

def candidate : List Raw → Option Concrete
  | [r] => match r.code.toNat % 8 with
    | 4 => (alu .w32 r).map .core
    | 5 => jump .w64 r
    | 6 => jump .w32 r
    | 7 => (alu .w64 r).map .core
    | _ => (memory r).map .core
  | [r, s] => (wide r.imm s.imm r.src.toNat).map fun v => .core (.wide r.dst v)
  | _ => none

end Dispatch

/-- Whole instruction, exactly one basic slot or two wide slots. -/
def decode (p : Profile) (f : Features) (rs : List Raw) : Option Concrete := do
  let i ← Dispatch.candidate rs
  if wellFormed p f i ∧ encode i = rs then some i else none

end Silmaril.Machine.BPF.ISA.Extended
