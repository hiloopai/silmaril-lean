module

public import Silmaril.Machine.BPF.ISA.Defs

/-! Linux v6.18 classic socket filters. See `docs/projects/bpf/Classic.md`
for the interpreter profile and the boundary of the packet abstraction. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Classic

open ISA (Byte SmallSize)
open ISA.Classic (Insn Register Source Alu Cond)

abbrev Word := BitVec 32
abbrev Program := Array Insn
abbrev Scratch := Word → Option Word

/-- `none` represents an unwritten scratch word. Only indices 0 through 15 are legal. -/
structure State where
  pc : Nat := 0
  a : Word := 0
  x : Word := 0
  mem : Scratch := fun _ => none

def State.get (s : State) : Register → Word
  | .a => s.a
  | .x => s.x

def State.set (s : State) (dst : Register) (v : Word) : State :=
  match dst with
  | .a => { s with a := v }
  | .x => { s with x := v }

def State.source (s : State) : Source → Word
  | .k v => v
  | .x => s.x

def State.store (s : State) (k v : Word) : State :=
  { s with mem := fun j => if j = k then some v else s.mem j }

def State.advance (s : State) (skip : Nat := 0) : State :=
  { s with pc := s.pc + 1 + skip }

inductive DropReason where
  | packet | zeroDivisor
  deriving DecidableEq, Repr

inductive Halt where
  | ret (value : Word)
  | drop (reason : DropReason)
  deriving DecidableEq, Repr

/-- Socket observation before any caller-specific trimming. Zero rejects the packet. -/
def Halt.value : Halt → Word
  | .ret v => v
  | .drop _ => 0

/-- Outside the domain of the classic VM. These cases have no socket verdict. -/
inductive Fault where
  | badPC | operand | uninitialized
  deriving DecidableEq, Repr

inductive Step where
  | next (s : State)
  | halt (h : Halt)
  | ub (fault : Fault)

inductive Outcome where
  | halt (h : Halt)
  | ub (fault : Fault)
  | exhausted
  deriving DecidableEq, Repr

structure Device where
  ifindex : Word
  hatype : BitVec 16

/-- Read-only socket context. Header offsets are relative to the start of `packet`.
Helper results are in host order. CPU and random observations can vary by instruction. -/
structure Env where
  packet : Array Byte := #[]
  headroom : Array Byte := #[]
  networkOffset : Int := 0
  macOffset : Option Int := none
  protocol : BitVec 16 := 0
  packetType : BitVec 3 := 0
  device : Option Device := none
  nlattr : Word → Word → Word := fun _ _ => 0
  nlattrNest : Word → Word → Word := fun _ _ => 0
  mark : Word := 0
  queue : BitVec 16 := 0
  rxhash : Word := 0
  cpu : Nat → Word := fun _ => 0
  vlanTag : BitVec 16 := 0
  vlanPresent : Bool := false
  payloadOffset : Word := 0
  random : Nat → Word := fun _ => 0
  vlanTPID : BitVec 16 := 0

def width : SmallSize → Nat
  | .b => 1
  | .h => 2
  | .w => 4

/-- The packet helper takes a signed 32-bit offset, including for indirect loads. -/
def resolveOffset (e : Env) (k : Word) : Option Int :=
  let i := k.toInt
  if i ≥ 0 then some i
  else if i ≥ -0x100000 then some (e.networkOffset + (i + 0x100000))
  else if i ≥ -0x200000 then e.macOffset.map (· + (i + 0x200000))
  else none

def byteAt (e : Env) (i : Int) : Option Byte :=
  if i ≥ 0 then e.packet[i.toNat]?
  else if i + e.headroom.size ≥ 0 then e.headroom[(i + e.headroom.size).toNat]?
  else none

@[simp] theorem byteAt_nat (e : Env) (i : Nat) : byteAt e i = e.packet[i]? := by
  simp [byteAt]

/-- Read in network order, allowing header-relative loads to straddle offset zero. -/
def readBE (e : Env) (i : Int) (acc : Word) : Nat → Option Word
  | 0 => some acc
  | n + 1 => do
    let b ← byteAt e i
    readBE e (i + 1) ((acc <<< 8) ||| b.setWidth 32) n

def packetLoad (e : Env) (size : SmallSize) (k : Word) : Except Halt Word :=
  match (resolveOffset e k).bind (fun i => readBE e i 0 (width size)) with
  | some v => .ok v
  | none => .error (.drop .packet)

/-- All sixteen SKF_AD selectors, in UAPI order. Only LD ABS dispatches here. -/
inductive Ancillary where
  | protocol | packetType | ifindex | nlattr | nlattrNest | mark | queue | hatype
  | rxhash | cpu | xorX | vlanTag | vlanPresent | payloadOffset | random | vlanTPID
  deriving DecidableEq, Repr

def ancillary? (k : Word) : Option Ancillary :=
  match (k - 0xfffff000).toNat with
  | 0 => some .protocol
  | 4 => some .packetType
  | 8 => some .ifindex
  | 12 => some .nlattr
  | 16 => some .nlattrNest
  | 20 => some .mark
  | 24 => some .queue
  | 28 => some .hatype
  | 32 => some .rxhash
  | 36 => some .cpu
  | 40 => some .xorX
  | 44 => some .vlanTag
  | 48 => some .vlanPresent
  | 52 => some .payloadOffset
  | 56 => some .random
  | 60 => some .vlanTPID
  | _ => none

/-- For a missing device the converted IFINDEX/HATYPE sequence exits with A unchanged. -/
def ancillaryLoad (e : Env) (s : State) : Ancillary → Except Halt Word
  | .protocol => .ok (e.protocol.setWidth 32)
  | .packetType => .ok (e.packetType.setWidth 32)
  | .ifindex => match e.device with
    | none => .error (.ret s.a)
    | some d => .ok d.ifindex
  | .nlattr => .ok (e.nlattr s.a s.x)
  | .nlattrNest => .ok (e.nlattrNest s.a s.x)
  | .mark => .ok e.mark
  | .queue => .ok (e.queue.setWidth 32)
  | .hatype => match e.device with
    | none => .error (.ret s.a)
    | some d => .ok (d.hatype.setWidth 32)
  | .rxhash => .ok e.rxhash
  | .cpu => .ok (e.cpu s.pc)
  | .xorX => .ok (s.a ^^^ s.x)
  | .vlanTag => .ok (e.vlanTag.setWidth 32)
  | .vlanPresent => .ok (if e.vlanPresent then 1 else 0)
  | .payloadOffset => .ok e.payloadOffset
  | .random => .ok (e.random s.pc)
  | .vlanTPID => .ok (e.vlanTPID.setWidth 32)

def absLoad (e : Env) (s : State) (size : SmallSize) (k : Word) : Except Halt Word :=
  match ancillary? k with
  | some field => ancillaryLoad e s field
  | none => packetLoad e size k

/-- Immediate restrictions and scratch bounds are checked even for dead instructions. -/
def validOperands : Insn → Bool
  | .loadMem _ k | .store _ k => k.toNat < 16
  | .alu .div (.k k) | .alu .mod (.k k) => k != 0
  | .alu .lsh (.k k) | .alu .rsh (.k k) => k.toNat < 32
  | .loadAbs _ k => k.toNat < 0xfffff000 || (ancillary? k).isSome
  | _ => true

/-- Unsigned ALU32. Register shift counts follow the Linux interpreter's five-bit mask. -/
def alu (op : Alu) (a b : Word) : Except Halt Word :=
  match op with
  | .add => .ok (a + b)
  | .sub => .ok (a - b)
  | .mul => .ok (a * b)
  | .div => if b = 0 then .error (.drop .zeroDivisor) else .ok (a.udiv b)
  | .mod => if b = 0 then .error (.drop .zeroDivisor) else .ok (a.umod b)
  | .and => .ok (a &&& b)
  | .or => .ok (a ||| b)
  | .xor => .ok (a ^^^ b)
  | .lsh => .ok (a <<< (b.toNat % 32))
  | .rsh => .ok (a >>> (b.toNat % 32))

def test (op : Cond) (a b : Word) : Bool :=
  match op with
  | .eq => a == b
  | .gt => a.toNat > b.toNat
  | .ge => a.toNat ≥ b.toNat
  | .set => (a &&& b) != 0

def writeResult (s : State) (dst : Register) : Except Halt Word → Step
  | .ok v => .next ((s.set dst v).advance)
  | .error h => .halt h

/-- One typed instruction. PC displacement counts instructions after the current one. -/
def execute (e : Env) (s : State) (i : Insn) : Step :=
  if validOperands i then
    match i with
    | .loadImm r k => writeResult s r (.ok k)
    | .loadLen r => writeResult s r (.ok (BitVec.ofNat 32 e.packet.size))
    | .loadMem r k => match s.mem k with
      | some v => writeResult s r (.ok v)
      | none => .ub .uninitialized
    | .store r k => .next ((s.store k (s.get r)).advance)
    | .loadAbs size k => writeResult s .a (absLoad e s size k)
    | .loadInd size k => writeResult s .a (packetLoad e size (k + s.x))
    | .loadMsh k => writeResult s .x ((packetLoad e .b k).map (fun (b : Word) => (b &&& 15) <<< 2))
    | .alu op src => writeResult s .a (alu op s.a (s.source src))
    | .neg => writeResult s .a (.ok (-s.a))
    | .ja k => .next (s.advance k.toNat)
    | .jump op src jt jf =>
      .next (s.advance (if test op s.a (s.source src) then jt.toNat else jf.toNat))
    | .retK k => .halt (.ret k)
    | .retA => .halt (.ret s.a)
    | .tax => writeResult s .x (.ok s.a)
    | .txa => writeResult s .a (.ok s.x)
  else .ub .operand

def step (p : Program) (e : Env) (s : State) : Step :=
  match p[s.pc]? with
  | none => .ub .badPC
  | some i => execute e s i

/-- Fuel counts fetched instructions, including the terminating instruction. -/
def run (p : Program) (e : Env) : Nat → State → Outcome
  | 0, _ => .exhausted
  | fuel + 1, s =>
    match step p e s with
    | .next t => run p e fuel t
    | .halt h => .halt h
    | .ub fault => .ub fault

/-- The extra fetch allows an unchecked program to diagnose falling off the end. -/
def eval (p : Program) (e : Env) : Outcome :=
  run p e (p.size + 1) {}

/-- Finite defined execution. The count includes the final halt, which may be a drop. -/
inductive Executes (p : Program) (e : Env) : State → Nat → Halt → Prop where
  | stop {s h} : step p e s = .halt h → Executes p e s 1 h
  | more {s t n h} : step p e s = .next t → Executes p e t n h → Executes p e s (n + 1) h

end Silmaril.Machine.BPF.Classic
