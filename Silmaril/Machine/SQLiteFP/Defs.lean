module

public import Silmaril.Machine.MachineIR.Defs

/-!
# Floating-point summaries for MachineIR

This is new Silmaril work using **Neel Krishnaswami’s** [SSA calculi](../../../docs/projects/compilers/ssa-v2/README.md)
from *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.

A summary is first-order data. Its right-hand sides read the entry snapshot.
They produce a fault or parallel assignments, with no instruction interpreter
or scratch register in the summary. See `docs/projects/sqlite-fp.md`.
-/

@[expose] public section
namespace Silmaril.Machine.SQLiteFP

open MachineIR (Op State Result ScalarRead)
open X86 (Word XReg Reg Mem)
open X86.Float hiding State Result
open Numeric.Float (Bits)

/-- Missing assignments preserve the corresponding entry fields. -/
structure Delta where
  xmm : Option (XReg × BitVec 128) := none
  gpr : Option (Reg × Word) := none
  flags : Option X86.Flags := none
  mxcsr : Option MXCSR := none
  memory : Option Process.Memory := none

def Delta.apply (d : Delta) (n : Nat) (s : State) : State where
  cpu := {
    core := { s.cpu.core with
      rip := s.cpu.core.rip + BitVec.ofNat 64 n
      regs := match d.gpr with
        | none => s.cpu.core.regs
        | some (r, v) => RegisterFile.write s.cpu.core.regs r v
      flags := d.flags.getD s.cpu.core.flags }
    xmm := match d.xmm with
      | none => s.cpu.xmm
      | some (r, v) => RegisterFile.write s.cpu.xmm r v
    mxcsr := d.mxcsr.getD s.cpu.mxcsr }
  memory := d.memory.getD s.memory

/-- Only a retiring computation installs its assignments. The handler's
MXCSR records pre-computation exceptions first, as in the scalar ISA. -/
def guarded (m : MXCSR) (e : Detected) (d : Delta) : Except Fault Delta :=
  if m.faults e then .error (.simd (m.faultRecord e))
  else .ok { d with mxcsr := some (m.record e.all) }

/-- A read must succeed before any numerical exceptions are considered. -/
def reading {α : Type} (v : Option α) (k : α → Except Fault Delta) : Except Fault Delta :=
  match v with
  | none => .error .memory
  | some y => k y

/-- PC offsets are relative to the *entry* RIP, modulo 2^64. -/
inductive LaneArg where
  | operand (src : XRM)
  | pc (offset : Word)
  deriving DecidableEq, Repr

def LaneArg.read (arg : LaneArg) (p : Precision) (s : State) : Option (Bits p.fmt) :=
  match arg with
  | .operand src => X86.Float.readLane p s.cpu s.memory src
  | .pc offset => X86.Float.loadLane p s.memory (s.cpu.core.rip + offset).toNat

/-- Computations consuming one scalar lane. The other operand, if any, is
read from the original XMM file. -/
inductive LaneUse where
  | zeroUpper (dst : XReg)
  | merge (dst : XReg)
  | arith (dst : XReg) (op : X86.Float.ArithOp)
  | sqrt (dst : XReg)
  | convert (dst : XReg)
  | round (dst : XReg) (ctrl : X86.Float.RoundImm)
  | mask (dst : XReg) (pred : X86.Float.CmpPred)
  | flags (lhs : XReg) (signaling : Bool)
  | integer (dst : Reg) (width : IntWidth) (truncate : Bool)
  deriving DecidableEq, Repr

def mergeLane (c : X86.Float.State) (p : Precision) (dst : XReg) (v : Bits p.fmt) : Delta :=
  { xmm := some (dst, setLane p (c.readX dst) v) }

def LaneUse.delta (k : LaneUse) (p : Precision) (c : X86.Float.State) (y : Bits p.fmt) :
    Except Fault Delta :=
  let m := c.mxcsr
  match k with
  | .zeroUpper dst => .ok { xmm := some (dst, X86.Float.zeroLane p y) }
  | .merge dst => .ok (mergeLane c p dst y)
  | .arith dst op =>
    let x := lane p (c.readX dst)
    match op.kind with
    | .inl a =>
      guarded m (Scalar.binaryDetected m p a x y)
        (mergeLane c p dst (Scalar.binary m p a x y).value)
    | .inr isMax =>
      guarded m (Scalar.minMaxDetected m p isMax x y)
        (mergeLane c p dst (Scalar.minMax m p isMax x y).value)
  | .sqrt dst =>
    guarded m (Scalar.sqrtDetected m p y) (mergeLane c p dst (Scalar.sqrt m p y).value)
  | .convert dst =>
    guarded m (Scalar.convertDetected m p y)
      (mergeLane c p.other dst (Scalar.convert m p y).value)
  | .round dst ctrl =>
    guarded m (Scalar.roundDetected m p ctrl y) (mergeLane c p dst (Scalar.round m p ctrl y).value)
  | .mask dst pred =>
    let x := lane p (c.readX dst)
    guarded m (Scalar.cmpDetected m p pred x y)
      (mergeLane c p dst (X86.Float.cmpMask p (Scalar.cmp m p pred x y).value))
  | .flags lhs signaling =>
    let x := lane p (c.readX lhs)
    guarded m (Scalar.compareDetected m p signaling x y)
      { flags := some (X86.Float.comisFlags (Scalar.compare m p signaling x y).value) }
  | .integer dst w truncate =>
    let mode := if truncate then .towardZero else m.rounding
    guarded m (Scalar.toIntDetected m p w mode y)
      { gpr := some (dst, w.toGpr (Scalar.toInt m p w mode y).value) }

/-- Symbolic operand reads and destinations. Precision on a packed copy or
bitwise operation affects its encoding only, so it drops out here. -/
inductive Formula where
  | lane (p : Precision) (arg : LaneArg) (k : LaneUse)
  | fromInt (p : Precision) (w : IntWidth) (arg : GRM) (dst : XReg)
  | copy (dst src : XReg)
  | toX (w : IntWidth) (dst : XReg) (src : Reg)
  | fromX (w : IntWidth) (dst : Reg) (src : XReg)
  | logic (op : X86.Float.LogicOp) (dst : XReg) (src : XRM)
  | store (p : Precision) (dst : Mem) (src : XReg)
  | loadControl (src : Mem)
  | storeControl (dst : Mem)
  deriving DecidableEq, Repr

def Formula.delta (f : Formula) (s : State) : Except Fault Delta :=
  let c := s.cpu
  let m := c.mxcsr
  match f with
  | .lane p arg k => reading (arg.read p s) (k.delta p c)
  | .fromInt p w arg dst =>
    reading (X86.Float.readInt w c s.memory arg) fun v =>
      guarded m (Scalar.ofIntDetected m p w v) (mergeLane c p dst (Scalar.ofInt m p w v).value)
  | .copy dst src => .ok { xmm := some (dst, c.readX src) }
  | .toX w dst src => .ok { xmm := some (dst, w.toXmm (c.core.read src)) }
  | .fromX w dst src => .ok { gpr := some (dst, w.ofXmm (c.readX src)) }
  | .logic op dst src =>
    match X86.Float.readPacked c s.memory src with
    | .error fault => .error fault
    | .ok v => .ok { xmm := some (dst, op.eval (c.readX dst) v) }
  | .store p dst src =>
    let bytes := X86.Float.encodeLane p (X86.Float.lane p (c.readX src))
    reading (s.memory.writeBytes (dst.addr c) bytes) fun mem => .ok { memory := some mem }
  | .loadControl src =>
    reading (X86.Float.load32 s.memory (src.addr c)) fun v =>
      if (⟨v⟩ : MXCSR).WellFormed then .ok { mxcsr := some ⟨v⟩ } else .error .reservedMxcsr
  | .storeControl dst =>
    reading (s.memory.writeBytes (dst.addr c) (X86.Float.le32 m.bits)) fun mem =>
      .ok { memory := some mem }

structure Summary where
  size : Nat
  rhs : Formula
  deriving DecidableEq, Repr

def Summary.eval (p : Summary) (s : State) : Result :=
  match p.rhs.delta s with
  | .error f => .error (.scalar f)
  | .ok d => .ok (d.apply p.size s)

/-- The typed scalar executor advances by the canonical encoding length,
even when an unvalidated primitive carries a different length. -/
def scalar (i : X86.Float.Instr) : Summary :=
  let rhs : Formula := match i with
    | .movs p dst src => .lane p (.operand (.reg src)) (.merge dst)
    | .load p dst src => .lane p (.operand (.mem src)) (.zeroUpper dst)
    | .store p dst src => .store p dst src
    | .movToX w dst src => .toX w dst src
    | .movFromX w dst src => .fromX w dst src
    | .movap _ dst src => .copy dst src
    | .arith op p dst src => .lane p (.operand src) (.arith dst op)
    | .sqrt p dst src => .lane p (.operand src) (.sqrt dst)
    | .cvtFromInt p w dst src => .fromInt p w src dst
    | .cvtToIntTrunc p w dst src => .lane p (.operand src) (.integer dst w true)
    | .cvtToInt p w dst src => .lane p (.operand src) (.integer dst w false)
    | .cvtPrec p dst src => .lane p (.operand src) (.convert dst)
    | .ucomi p lhs src => .lane p (.operand src) (.flags lhs false)
    | .comi p lhs src => .lane p (.operand src) (.flags lhs true)
    | .logic op _ dst src => .logic op dst src
    | .round p dst src ctrl => .lane p (.operand src) (.round dst ctrl)
    | .cmp p pred dst src => .lane p (.operand src) (.mask dst pred)
    | .ldmxcsr src => .loadControl src
    | .stmxcsr dst => .storeControl dst
  ⟨(X86.Float.encode i).length, rhs⟩

def relative (i : ScalarRead) : Summary :=
  let k : LaneUse := match i.kind with
    | .load => .zeroUpper i.dst
    | .compare => .flags i.dst true
    | .binary op => .arith i.dst op
  ⟨8, .lane .double (.pc (8 + i.disp.signExtend 64)) k⟩

/-- Recognize exactly the two primitive families. No fallback interpreter. -/
def summarize? : Op → Option Summary
  | .prim (.scalar i) _ => some (scalar i)
  | .prim (.relative i) _ => some (relative i)
  | _ => none

/-- MachineIR backend. Returning `none` declines translation. Returning
a function that raises a fault stops execution. -/
def backend (op : Op) : Option (State → Result) :=
  (summarize? op).map Summary.eval

/-- Continue a checked run after applying all assignments or return the
scalar stop. Refusals from later fetches are propagated unchanged. -/
def resume (n : Nat) (s : State) (next : State → Except MachineIR.Refusal Result)
    (out : Except Fault Delta) : Except MachineIR.Refusal Result :=
  match out with
  | .error f => .ok (.error (.scalar f))
  | .ok d => next (d.apply n s)

end Silmaril.Machine.SQLiteFP
