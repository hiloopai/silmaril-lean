module

public import Silmaril.Machine.BPF.ISA.Wire

/-! RFC 9669 instruction codec. The Linux profile additionally permits a
nonnegative kfunc fd-array index. Neither profile resolves external references. -/

@[expose] public section
namespace Silmaril.Machine.BPF.ISA.Extended

variable {H K : Type}

inductive Profile where
  | rfc9669 | linux618
  deriving DecidableEq, Repr

/-- Instruction-family switches, independent of RFC conformance groups. -/
structure Features where
  helpers : Bool
  kfuncs : Bool
  localCalls : Bool
  relocations : Bool
  packet : Bool
  atomics : Bool
  deriving DecidableEq, Repr

def Features.all : Features := ⟨true, true, true, true, true, true⟩
def Features.disabled : Features := ⟨false, false, false, false, false, false⟩

def Core.enabled (f : Features) : Core → Bool
  | .localCall _ => f.localCalls
  | .wide _ (.literal _) => true
  | .wide .. => f.relocations
  | .loadAbs .. | .loadInd .. => f.packet
  | .atomic .. => f.atomics
  | _ => true

def Insn.enabled (f : Features) : Insn H K → Bool
  | .core i => i.enabled f
  | .helper _ => f.helpers
  | .kfunc _ => f.kfuncs

/-- Intrinsic absence of every switchable family. -/
abbrev FeatureFree := {i : Core // i.enabled .disabled}

def Insn.disable : Insn H K → Option FeatureFree
  | .core i => if h : i.enabled .disabled then some ⟨i, h⟩ else none
  | _ => none

def validReg (r : Reg) : Bool := r.toNat ≤ 10

def Source.valid : Source → Bool
  | .reg r => validReg r
  | .imm _ => true

/-- Register numbers and the MOVSX width constraint. R10 writability and
operand semantics are outside this structural check. -/
def Core.valid : Core → Bool
  | .alu _ _ r s | .jump _ _ r s _ | .store _ r _ s => validReg r && s.valid
  | .neg _ r | .swap _ _ r | .wide r _ | .loadInd _ r _ => validReg r
  | .movsx w z d s => validReg d && validReg s && !(w == .w32 && z == .w)
  | .load _ d s _ | .loadSigned _ d s _ | .atomic _ _ d s _ => validReg d && validReg s
  | .ja _ | .ja32 _ | .localCall _ | .exit | .loadAbs .. => true

def valid (p : Profile) : Concrete → Bool
  | .core i => i.valid
  | .helper _ => true
  | .kfunc id => match p with
    | .rfc9669 => id.moduleIndex == 0
    | .linux618 => 0 ≤ id.moduleIndex.toInt

def wellFormed (p : Profile) (f : Features) (i : Concrete) : Bool :=
  valid p i && i.enabled f

def Width.aluClass : Width → Nat
  | .w32 => 4 | .w64 => 7

def Width.jumpClass : Width → Nat
  | .w32 => 6 | .w64 => 5

def Alu.code : Alu → Nat
  | .add => 0x00 | .sub => 0x10 | .mul => 0x20 | .div | .sdiv => 0x30
  | .or => 0x40 | .and => 0x50 | .lsh => 0x60 | .rsh => 0x70
  | .mod | .smod => 0x90 | .xor => 0xa0 | .mov => 0xb0 | .arsh => 0xc0

def Alu.off : Alu → Off
  | .sdiv | .smod => 1 | _ => 0

def Cond.code : Cond → Nat
  | .eq => 0x10 | .gt => 0x20 | .ge => 0x30 | .set => 0x40 | .ne => 0x50
  | .sgt => 0x60 | .sge => 0x70 | .lt => 0xa0 | .le => 0xb0
  | .slt => 0xc0 | .sle => 0xd0

def Atomic.code : Atomic → Imm
  | .add f => if f then 0x01 else 0x00
  | .or f => if f then 0x41 else 0x40
  | .and f => if f then 0x51 else 0x50
  | .xor f => if f then 0xa1 else 0xa0
  | .xchg => 0xe1 | .cmpxchg => 0xf1

def sizeCode : Size → Nat
  | .w => 0 | .h => 8 | .b => 16 | .dw => 24

def smallCode : SmallSize → Nat
  | .w => 0 | .h => 8 | .b => 16

def sxBits : SmallSize → Off
  | .b => 8 | .h => 16 | .w => 32

def Swap.code : Swap → Byte
  | .le => 0xd4 | .be => 0xdc | .bswap => 0xd7

def SwapWidth.bits : SwapWidth → Imm
  | .w16 => 16 | .w32 => 32 | .w64 => 64

/-- The slot order of literal halves is always low then high. -/
def Wide.fields : Wide → Reg × Imm × Imm
  | .literal v => (0, Wire.split .little 32 v)
  | .mapFd fd => (1, fd, 0)
  | .mapValue fd off => (2, fd, off)
  | .variableAddr id => (3, id, 0)
  | .codeAddr rel => (4, rel, 0)
  | .mapIdx idx => (5, idx, 0)
  | .mapIdxValue idx off => (6, idx, off)

def binary (code : Nat) (dst : Reg) (off : Off) : Source → Raw
  | .imm v => ⟨BitVec.ofNat 8 code, dst, 0, off, v⟩
  | .reg r => ⟨BitVec.ofNat 8 (code + 8), dst, r, off, 0⟩

def Core.encode : Core → List Raw
  | .alu w op d s => [binary (op.code + w.aluClass) d op.off s]
  | .neg w d => [⟨BitVec.ofNat 8 (0x80 + w.aluClass), d, 0, 0, 0⟩]
  | .movsx w z d s => [⟨BitVec.ofNat 8 (0xb8 + w.aluClass), d, s, sxBits z, 0⟩]
  | .swap op w d => [⟨op.code, d, 0, 0, w.bits⟩]
  | .ja off => [⟨0x05, 0, 0, off, 0⟩]
  | .ja32 v => [⟨0x06, 0, 0, 0, v⟩]
  | .jump w op d s off => [binary (op.code + w.jumpClass) d off s]
  | .localCall rel => [⟨0x85, 0, 1, 0, rel⟩]
  | .exit => [⟨0x95, 0, 0, 0, 0⟩]
  | .load z d b off => [⟨BitVec.ofNat 8 (0x61 + sizeCode z), d, b, off, 0⟩]
  | .loadSigned z d b off => [⟨BitVec.ofNat 8 (0x81 + smallCode z), d, b, off, 0⟩]
  | .store z b off (.imm v) => [⟨BitVec.ofNat 8 (0x62 + sizeCode z), b, 0, off, v⟩]
  | .store z b off (.reg r) => [⟨BitVec.ofNat 8 (0x63 + sizeCode z), b, r, off, 0⟩]
  | .atomic w op b s off => [⟨if w == .w32 then 0xc3 else 0xdb, b, s, off, op.code⟩]
  | .wide d v =>
    let (tag, lo, hi) := v.fields
    [⟨0x18, d, tag, 0, lo⟩, ⟨0, 0, 0, 0, hi⟩]
  | .loadAbs z v => [⟨BitVec.ofNat 8 (0x20 + smallCode z), 0, 0, 0, v⟩]
  | .loadInd z r v => [⟨BitVec.ofNat 8 (0x40 + smallCode z), 0, r, 0, v⟩]

/-- Resolve only the external references. No assumptions on identifier maps. -/
def encodeWith (h : H → Imm) (k : K → KfuncId) : Insn H K → List Raw
  | .core i => i.encode
  | .helper id => [⟨0x85, 0, 0, 0, h id⟩]
  | .kfunc id => [⟨0x85, 0, 2, (k id).moduleIndex, (k id).btfId⟩]

def encode : Concrete → List Raw := encodeWith id id

end Silmaril.Machine.BPF.ISA.Extended
