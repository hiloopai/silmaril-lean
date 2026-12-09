module

public import Silmaril.Machine.BPF.ISA.Types

/-! Socket BPF opcode syntax from Linux v6.18 `chk_code_allowed`.
No scratch-index, branch-target or other execution checks. -/

@[expose] public section
namespace Silmaril.Machine.BPF.ISA.Classic

def Alu.code : Alu → Nat
  | .add => 0x00 | .sub => 0x10 | .mul => 0x20 | .div => 0x30
  | .or => 0x40 | .and => 0x50 | .lsh => 0x60 | .rsh => 0x70
  | .mod => 0x90 | .xor => 0xa0

def Cond.code : Cond → Nat
  | .eq => 0x10 | .gt => 0x20 | .ge => 0x30 | .set => 0x40

def sizeCode : SmallSize → Nat
  | .w => 0 | .h => 8 | .b => 16

def Register.code : Register → Nat
  | .a => 0 | .x => 1

def Source.code : Source → Nat
  | .k _ => 0 | .x => 8

def Source.value : Source → Imm
  | .k v => v | .x => 0

def stmt (code : Nat) (k : Imm) : Raw := ⟨BitVec.ofNat 16 code, 0, 0, k⟩

/-- Canonical encoding clears unused fields. -/
def encode : Insn → Raw
  | .loadImm r k => stmt r.code k
  | .loadLen r => stmt (0x80 + r.code) 0
  | .loadMem r k => stmt (0x60 + r.code) k
  | .store r k => stmt (2 + r.code) k
  | .loadAbs s k => stmt (0x20 + sizeCode s) k
  | .loadInd s k => stmt (0x40 + sizeCode s) k
  | .loadMsh k => stmt 0xb1 k
  | .alu op src => stmt (4 + op.code + src.code) src.value
  | .neg => stmt 0x84 0
  | .ja k => stmt 5 k
  | .jump op src jt jf => ⟨BitVec.ofNat 16 (5 + op.code + src.code), jt, jf, src.value⟩
  | .retK k => stmt 6 k
  | .retA => stmt 0x16 0
  | .tax => stmt 7 0
  | .txa => stmt 0x87 0

def aluOf : Nat → Option Alu
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .div
  | 4 => some .or | 5 => some .and | 6 => some .lsh | 7 => some .rsh
  | 9 => some .mod | 10 => some .xor | _ => none

def condOf : Nat → Option Cond
  | 1 => some .eq | 2 => some .gt | 3 => some .ge | 4 => some .set | _ => none

/-- Parse the full 16-bit opcode, discarding fields unused by that opcode. -/
def decodeLoose (r : Raw) : Option Insn :=
  match r.code.toNat with
  | 0x00 => some (.loadImm .a r.k) | 0x01 => some (.loadImm .x r.k)
  | 0x80 => some (.loadLen .a) | 0x81 => some (.loadLen .x)
  | 0x60 => some (.loadMem .a r.k) | 0x61 => some (.loadMem .x r.k)
  | 0x02 => some (.store .a r.k) | 0x03 => some (.store .x r.k)
  | 0x20 => some (.loadAbs .w r.k) | 0x28 => some (.loadAbs .h r.k)
  | 0x30 => some (.loadAbs .b r.k)
  | 0x40 => some (.loadInd .w r.k) | 0x48 => some (.loadInd .h r.k)
  | 0x50 => some (.loadInd .b r.k) | 0xb1 => some (.loadMsh r.k)
  | 0x84 => some .neg | 0x05 => some (.ja r.k)
  | 0x06 => some (.retK r.k) | 0x16 => some .retA
  | 0x07 => some .tax | 0x87 => some .txa
  | n =>
    let src := if n % 16 < 8 then Source.k r.k else .x
    match n % 8 with
    | 4 => (aluOf (n / 16)).map (.alu · src)
    | 5 => (condOf (n / 16)).map (.jump · src r.jt r.jf)
    | _ => none

/-- Strict inverse accepts only canonical records. -/
def decode (r : Raw) : Option Insn := do
  let i ← decodeLoose r
  if encode i = r then some i else none

end Silmaril.Machine.BPF.ISA.Classic
