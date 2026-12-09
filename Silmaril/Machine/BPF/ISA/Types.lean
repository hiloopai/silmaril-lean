module

/-! Linux v6.18 socket BPF and RFC 9669 instruction syntax. Signed fields retain
their wire bits. Use `BitVec.toInt` for their two's-complement interpretation.
Register validity, relocation and program validity are separate from field width. -/

@[expose] public section
namespace Silmaril.Machine.BPF.ISA

inductive Endian where
  | little | big
  deriving DecidableEq, Repr

abbrev Byte := BitVec 8
abbrev Off := BitVec 16
abbrev Imm := BitVec 32
abbrev Reg := BitVec 4

inductive Size where
  | b | h | w | dw
  deriving DecidableEq, Repr

/-- Classic packet access and signed eBPF loads have no doubleword form. -/
inductive SmallSize where
  | b | h | w
  deriving DecidableEq, Repr

namespace Classic

/-- Linux `struct sock_filter`. All four fields are unsigned. -/
structure Raw where
  code : BitVec 16
  jt : Byte
  jf : Byte
  k : BitVec 32
  deriving DecidableEq, Repr

inductive Register where
  | a | x
  deriving DecidableEq, Repr

inductive Source where
  | k (value : BitVec 32)
  | x
  deriving DecidableEq, Repr

inductive Alu where
  | add | sub | mul | div | or | and | lsh | rsh | mod | xor
  deriving DecidableEq, Repr

inductive Cond where
  | eq | gt | ge | set
  deriving DecidableEq, Repr

inductive Insn where
  | loadImm (dst : Register) (k : BitVec 32)
  | loadLen (dst : Register)
  | loadMem (dst : Register) (index : BitVec 32)
  | store (src : Register) (index : BitVec 32)
  | loadAbs (size : SmallSize) (k : BitVec 32)
  | loadInd (size : SmallSize) (k : BitVec 32)
  | loadMsh (k : BitVec 32)
  | alu (op : Alu) (src : Source)
  | neg
  | ja (k : BitVec 32)
  | jump (op : Cond) (src : Source) (jt jf : Byte)
  | retK (k : BitVec 32)
  | retA | tax | txa
  deriving DecidableEq, Repr

end Classic

namespace Extended

/-- One Linux `struct bpf_insn` slot, including reserved field values. -/
structure Raw where
  code : Byte
  dst : Reg
  src : Reg
  off : Off
  imm : Imm
  deriving DecidableEq, Repr

inductive Width where
  | w32 | w64
  deriving DecidableEq, Repr

inductive Source where
  | imm (value : Imm)
  | reg (value : Reg)
  deriving DecidableEq, Repr

inductive Alu where
  | add | sub | mul | div | sdiv | or | and | lsh | rsh | mod | smod | xor | mov | arsh
  deriving DecidableEq, Repr

inductive Cond where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle
  deriving DecidableEq, Repr

inductive Swap where
  | le | be | bswap
  deriving DecidableEq, Repr

inductive SwapWidth where
  | w16 | w32 | w64
  deriving DecidableEq, Repr

inductive Atomic where
  | add (fetch : Bool) | or (fetch : Bool) | and (fetch : Bool) | xor (fetch : Bool)
  | xchg | cmpxchg
  deriving DecidableEq, Repr

/-- Tags 0 through 6 of RFC 9669 Table 12 in wire order. -/
inductive Wide where
  | literal (value : BitVec 64)
  | mapFd (fd : Imm)
  | mapValue (fd offset : Imm)
  | variableAddr (id : Imm)
  | codeAddr (relative : Imm)
  | mapIdx (index : Imm)
  | mapIdxValue (index offset : Imm)
  deriving DecidableEq, Repr

/-- Instructions independent of the two external call identifier types.
Local calls use signed slot displacements from the following slot. -/
inductive Core where
  | alu (width : Width) (op : Alu) (dst : Reg) (src : Source)
  | neg (width : Width) (dst : Reg)
  | movsx (width : Width) (size : SmallSize) (dst src : Reg)
  | swap (op : Swap) (width : SwapWidth) (dst : Reg)
  | ja (off : Off)
  | ja32 (imm : Imm)
  | jump (width : Width) (op : Cond) (dst : Reg) (src : Source) (off : Off)
  | localCall (relative : Imm)
  | exit
  | load (size : Size) (dst base : Reg) (off : Off)
  | loadSigned (size : SmallSize) (dst base : Reg) (off : Off)
  | store (size : Size) (base : Reg) (off : Off) (src : Source)
  | atomic (width : Width) (op : Atomic) (base src : Reg) (off : Off)
  | wide (dst : Reg) (value : Wide)
  | loadAbs (size : SmallSize) (imm : Imm)
  | loadInd (size : SmallSize) (src : Reg) (imm : Imm)
  deriving DecidableEq, Repr

/-- Linux kfunc BTF identifier and signed fd-array index (zero for vmlinux). -/
structure KfuncId where
  btfId : Imm
  moduleIndex : Off
  deriving DecidableEq, Repr

inductive Insn (H K : Type) where
  | core (i : Core)
  | helper (id : H)
  | kfunc (id : K)
  deriving DecidableEq, Repr

abbrev Concrete := Insn Imm KfuncId
abbrev NoExternal := Insn Empty Empty

variable {H H' K K' : Type}

def Insn.map (h : H → H') (k : K → K') : Insn H K → Insn H' K'
  | .core i => .core i
  | .helper id => .helper (h id)
  | .kfunc id => .kfunc (k id)

def Insn.slots : Insn H K → Nat
  | .core (.wide ..) => 2
  | _ => 1

end Extended
end Silmaril.Machine.BPF.ISA
