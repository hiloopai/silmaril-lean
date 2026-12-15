module

public import Silmaril.X86.Float.Semantics
public import Silmaril.X86.Ext9.Defs

/-! Additional operand forms present in the pinned SQLite build. These are
new handwritten model clauses. See the Intel SDM, vol. 2, for the encodings. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR
open Silmaril.X86
open Silmaril.Process (Memory)

/-- Legacy, no REX, binary64 memory source at next RIP + signed disp32. -/
inductive Relative where
  | load
  | compare
  | binary (op : Silmaril.X86.Float.ArithOp)
  deriving DecidableEq, Repr

structure ScalarRead where
  kind : Relative
  dst : XReg
  disp : BitVec 32
  deriving DecidableEq, Repr

def ScalarRead.decode : List Byte → Option (ScalarRead × Nat)
  | p :: 0x0f :: op :: m :: rest => do
    guard (m &&& 0xc7 == 0x05)
    let kind ← match p, op with
      | 0xf2, 0x10 => some Relative.load
      | 0x66, 0x2f => some Relative.compare
      | 0xf2, 0x58 => some (.binary .add)
      | 0xf2, 0x59 => some (.binary .mul)
      | 0xf2, 0x5c => some (.binary .sub)
      | 0xf2, 0x5e => some (.binary .div)
      | _, _ => none
    let .ok d _ := Ext.pImm32 rest | none
    return (⟨kind, XReg.ofBitVec ((m >>> 3).setWidth 4), d⟩, 8)
  | _ => none

/-- Reuse the scalar ISA on a private copy of the register file. These
forms have no GPR output. Keep the scalar result, flags, MXCSR and faults,
restore the original GPRs and advance by the actual encoding's length. -/
def ScalarRead.exec (i : ScalarRead) (s : Silmaril.X86.Float.State) (m : Memory) :
    Silmaril.X86.Float.Result :=
  let next := s.core.rip + 8
  let src : Silmaril.X86.Mem := { base := .rax, disp := i.disp }
  let j : Silmaril.X86.Float.Instr := match i.kind with
    | .load => .load .double i.dst src
    | .compare => .comi .double i.dst (.mem src)
    | .binary op => .arith op .double i.dst (.mem src)
  match j.exec { s with core := s.core.write .rax next } m with
  | .fault f => .fault f
  | .commit t mem => .commit { t with core := { t.core with regs := s.core.regs, rip := next } } mem

inductive Small where
  | negAcc (size : Ext.Narrow)
  | cmovne16 (dst : Reg) (src : Ext.Mem)
  | movsx16 (dst : Reg) (src : Ext.Mem)
  deriving DecidableEq, Repr

/-- NEG AL/AX and two word destination forms with memory sources only.
REX.W must be clear. No high-byte register ambiguity. -/
def Small.decode (bytes : List Byte) : Option (Small × Nat) :=
  match bytes with
  | 0xf6 :: 0xd8 :: _ => some (.negAcc .b, 2)
  | 0x66 :: 0xf7 :: 0xd8 :: _ => some (.negAcc .w, 3)
  | _ => do
    let .ok (false, .opsize, rex, .two op) tail := Ext.pHead bytes | none
    guard (!(rex.getD Ext.Rex.zero).w)
    let .ok mp rest := Ext8.pM tail | none
    let .mem src := Ext9.rmOf rex mp | none
    let dst := Ext9.regOf rex mp
    let i ← match op with
      | 0x45 => some (Small.cmovne16 dst src)
      | 0xbe => some (Small.movsx16 dst src)
      | _ => none
    return (i, bytes.length - rest.length)

/-- The CMOV source is read even when the condition is false. All three
forms preserve the high bits of the destination. Only NEG changes flags. -/
def Small.exec (i : Small) (s : Silmaril.X86.State) (m : Memory) (next : Word) : Ext.Result :=
  match i with
  | .negAcc size =>
    let x := (s.read .rax).setWidth size.bits
    Ext.retire next (Ext.writeNarrow size (.reg .rax) (-x) { s with flags := Ext.negFlagsN x } m next)
  | .cmovne16 dst src =>
    match Ext.readNarrow .w (.mem src) s m next with
    | none => .dataFault
    | some x =>
      match Ext.Cond.ne.eval s.flags with
      | none => .undefinedCondition .ne
      | some false => .ok { s with rip := next } m
      | some true => Ext.retire next (Ext.writeNarrow .w (.reg dst) x s m next)
  | .movsx16 dst src =>
    match Ext.readNarrow .b (.mem src) s m next with
    | none => .dataFault
    | some x => Ext.retire next (Ext.writeNarrow .w (.reg dst) (x.signExtend 16) s m next)

end Silmaril.Machine.MachineIR
