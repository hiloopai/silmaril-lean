module

public import Silmaril.Machine.MachineIR.Rewrite.Defs

/-!
# SIMD summaries for the MachineIR instance of Neel Krishnaswami's SSA

Each summary describes a single write in terms of the incoming register file
and at most one memory access. Its interpreter works directly on the low
128-bit register file. No summary contains an instruction or a callback.
-/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Plan.Vector

open MachineIR
open Silmaril.X86 hiding State
open Silmaril.X86.Features hiding State Result
open Silmaril.Process (Memory)

/-- All relative addresses use the end of the current instruction, modulo 2^64. -/
def next (s : State) (n : Nat) : Word := s.cpu.core.rip + BitVec.ofNat 64 n

def address (s : State) (n : Nat) : SsePacked.Addr → Nat
  | .mem m => (m.effectiveAddress s.cpu.core.read).toNat
  | .rip d => (next s n + d.signExtend 64).toNat

/-- Retirement assigns RIP and one of these destinations. -/
inductive Write where
  | xmm (dst : XReg) (value : BitVec 128)
  | gpr (dst : Reg) (value : Word)
  | memory (after : Memory)

def Write.commit (w : Write) (s : State) (n : Nat) : State :=
  let core := { s.cpu.core with rip := next s n }
  match w with
  | .xmm r v => ⟨{ s.cpu with core, xmm := RegisterFile.write s.cpu.xmm r v }, s.memory⟩
  | .gpr r v => ⟨{ s.cpu with core := core.write r v }, s.memory⟩
  | .memory m => ⟨{ s.cpu with core }, m⟩

/-- Distinct codecs and stop tags are intentional. -/
inductive Input where
  | reg (r : XReg)
  | legacy (aligned : Bool) (m : Ext.Mem)
  | sse2 (m : Mem)
  | packed (a : SsePacked.Addr)
  deriving DecidableEq, Repr

def access {α : Type} (fault : Stop) : Option α → Except Stop α
  | none => .error fault
  | some v => .ok v

def Input.read (arg : Input) (s : State) (n : Nat) : Except Stop (BitVec 128) :=
  match arg with
  | .reg r => .ok (s.cpu.xmm r)
  | .legacy aligned m =>
    let a := m.addr s.cpu.core (next s n)
    if aligned && a.toNat % 16 != 0 then .error .alignment
    else access .memory (Sse9.load128 s.memory a)
  | .sse2 m =>
    let a := (m.effectiveAddress s.cpu.core.read).toNat
    if a % 16 != 0 then .error (.packed .generalProtection)
    else access (.packed .dataFault) ((s.memory.readBytes a 16).bind X86.Float.ofLe128?)
  | .packed a =>
    (SsePacked.readMem 128 true s.memory (address s n a)).mapError Stop.packed

/-- Pure 128-bit expressions over the old destination and one input. -/
inductive Combine where
  | copy | low64 | xor | interleave32 | interleave64 | highToLow
  | binary (op : Sse2.BinOp)
  | shuffle32 (imm : Byte)
  | shiftBytes (left : Bool) (imm : Byte)
  | integer (op : SsePacked.PIntOp)
  | shuffle (k : SsePacked.ShufKind) (imm : Byte)
  | shufflePair (p : X86.Float.Precision) (imm : Byte)
  | logic (op : X86.Float.LogicOp)
  deriving DecidableEq, Repr

def Combine.eval (f : Combine) (d v : BitVec 128) : BitVec 128 :=
  match f with
  | .copy => v
  | .low64 => (v.setWidth 64).setWidth 128
  | .xor => d ^^^ v
  | .interleave32 => Sse9.unpackLoDq d v
  | .interleave64 => v.setWidth 64 ++ d.setWidth 64
  | .highToLow => d.extractLsb' 64 64 ++ v.extractLsb' 64 64
  | .binary op => op.eval d v
  | .shuffle32 imm => Sse2.pshufd imm v
  | .shiftBytes left imm => Sse2.shiftBytes left imm v
  | .integer op => op.eval d v
  | .shuffle k imm => k.eval imm v
  | .shufflePair p imm => SsePacked.shufpEval p imm d v
  | .logic op => op.eval d v

inductive Effect where
  | clear (dst : XReg)
  | vector (dst : XReg) (f : Combine) (arg : Input)
  | widen (dst : XReg) (sz : Ext.Sz) (arg : Ext.RM)
  | narrow (dst : Reg) (sz : Ext.Sz) (src : XReg)
  | store (aligned : Bool) (m : Ext.Mem) (src : XReg)
  | storeLow (m : Ext.Mem) (sz : Ext.Sz) (src : XReg)
  | insert (dst : XReg) (arg : X86.Float.GRM) (imm : Byte)
  | extract (dst : Reg) (src : XReg) (imm : Byte)
  | half (dst : XReg) (high : Bool) (a : SsePacked.Addr)
  deriving DecidableEq, Repr

def read16 (s : State) : X86.Float.GRM → Option (BitVec 16)
  | .reg r => some ((s.cpu.core.read r).setWidth 16)
  | .mem m => (s.memory.readBytes (m.effectiveAddress s.cpu.core.read).toNat 2).bind Sse2.ofLe16?

/-- Reads and alignment tests precede the write. A stop has no successor. -/
def Effect.compute (e : Effect) (s : State) (n : Nat) : Except Stop Write :=
  let x := s.cpu.xmm
  let pc := next s n
  match e with
  | .clear d => .ok (.xmm d 0)
  | .vector d f arg => (arg.read s n).map fun v => .xmm d (f.eval (x d) v)
  | .widen d sz arg =>
    (access .memory (Ext.readRM sz arg s.cpu.core s.memory pc)).map fun v => .xmm d (v.setWidth 128)
  | .narrow d sz r => .ok (.gpr d (((x r).setWidth sz.bits).setWidth 64))
  | .store aligned m r =>
    let a := m.addr s.cpu.core pc
    if aligned && a.toNat % 16 != 0 then .error .alignment
    else (access .memory (Sse9.store128 s.memory a (x r))).map Write.memory
  | .storeLow m sz r =>
    (access .memory (Ext.storeN s.memory (m.addr s.cpu.core pc) sz.bytes
      (((x r).setWidth sz.bits).setWidth 64))).map Write.memory
  | .insert d arg imm =>
    (access (.packed .dataFault) (read16 s arg)).map fun v =>
      .xmm d (Sse2.insertWord imm v (x d))
  | .extract d r imm => .ok (.gpr d (((Sse2.extractWord imm (x r)).setWidth 32).setWidth 64))
  | .half d high a =>
    (access (.packed .dataFault) (SsePacked.loadW 64 s.memory (address s n a))).map fun v =>
      .xmm d (if high then v ++ (x d).extractLsb' 0 64 else (x d).extractLsb' 64 64 ++ v)

structure Summary where
  length : Nat
  effect : Effect
  deriving DecidableEq, Repr

def Summary.eval (q : Summary) (s : State) : Result :=
  (q.effect.compute s q.length).map fun w => w.commit s q.length

def legacyInput (aligned : Bool) : Sse9.XRM → Input
  | .reg r => .reg r
  | .mem m => .legacy aligned m

def simd : Sse9.Instr → Effect
  | .load k d src => .vector d .copy (legacyInput k.aligned src)
  | .store _ (.reg d) r => .vector d .copy (.reg r)
  | .store k (.mem m) r => .store k.aligned m r
  | .movToX sz d src => .widen d sz src
  | .movFromX sz (.reg d) r => .narrow d sz r
  | .movFromX sz (.mem m) r => .storeLow m sz r
  | .movqLoad d (.reg r) | .movqStore (.reg d) r => .vector d .low64 (.reg r)
  | .movqLoad d (.mem m) => .widen d .q (.mem m)
  | .movqStore (.mem m) r => .storeLow m .q r
  | .pxor d src | .xorps d src =>
    if src = .reg d then .clear d else .vector d .xor (legacyInput true src)
  | .punpcklqdq d src => .vector d .interleave64 (legacyInput true src)
  | .punpckldq d src => .vector d .interleave32 (legacyInput true src)

def sse2Input : X86.Float.XRM → Input
  | .reg r => .reg r
  | .mem m => .sse2 m

def sse2 : Sse2.Instr → Option Effect
  | .binop op d src => some (.vector d (.binary op) (sse2Input src))
  | .pshufd d src imm => some (.vector d (.shuffle32 imm) (sse2Input src))
  | .shiftBytes left d imm => some (.vector d (.shiftBytes left imm) (.reg d))
  | .pinsrw d src imm => some (.insert d src imm)
  | .pextrw d src imm => some (.extract d src imm)
  | _ => none

def packedInput : SsePacked.Src → Input
  | .reg r => .reg r
  | .mem a => .packed a

def packed : SsePacked.Instr → Option Effect
  | .movHalfLoad high _ d a => some (.half d high a)
  | .movhlps d r => some (.vector d .highToLow (.reg r))
  | .pint op d src => some (.vector d (.integer op) (packedInput src))
  | .pshuf k d src imm => some (.vector d (.shuffle k imm) (packedInput src))
  | .shufp p d src imm => some (.vector d (.shufflePair p imm) (packedInput src))
  | .logicRip op _ d disp => some (.vector d (.logic op) (.packed (.rip disp)))
  | _ => none

/-- Refusal here means no rewrite. It is never an execution result. -/
def summarize : Op → Option Summary
  | .prim (.simd i) n => some ⟨n, simd i⟩
  | .prim (.sse2 i) n => (sse2 i).map (Summary.mk n)
  | .prim (.packed i) n => (packed i).map (Summary.mk n)
  | _ => none

/-- Exact-slice decoding with the same precedence and length checks as MachineIR. -/
def fromBytes (bytes : List Byte) : Option Summary := (compile bytes).bind summarize

/-- Compose with other backends via MachineIR.Rewrite.select. -/
def backend : Rewrite.Backend := fun op => (summarize op).map Summary.eval

end Silmaril.Machine.MachineIR.Plan.Vector
