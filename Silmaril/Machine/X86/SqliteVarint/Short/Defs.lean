module

public import Silmaril.Machine.X86.SqliteVarint.Defs
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture

/-! The caller boundary for the native SQLite leaf functions. -/

@[expose] public section

namespace Silmaril.X86.SqliteVarint

open Silmaril.Process (Memory Region)
open Silmaril.Machine.Ghidra.Varint
open Short (Call)
open Monotonicity (Program)

def layout : Codec.Layout := ⟨16, 32, 72⟩

/-- Only the short buffer and the result are writable. Neither slot is writable. -/
def regions : List Region :=
  let ro := Silmaril.Process.Permissions.mk true false false
  let rw := Silmaril.Process.Permissions.mk true true false
  [⟨0, 16, ro⟩, ⟨16, 2, rw⟩, ⟨18, 14, ro⟩, ⟨32, 8, rw⟩, ⟨40, 40, ro⟩]

/-- Pointwise equality includes uninitialized bytes and the entire external suffix. -/
structure Represents (s : Codec.State) (m : Memory) : Prop where
  base : s.base = 0
  size : 80 ≤ s.bytes.size
  maps : m.regions = regions
  atByte : ∀ i, m.bytes.get? i = s.bytes[i]?.join.map UInt8.toBitVec

def Slot (s : Codec.State) (sp : Nat) (link : Word) : Prop :=
  ∀ i : Fin 8, s.bytes[sp + i.val]?.join.map UInt8.toBitVec =
    some (Silmaril.Machine.LittleEndian.wordByte link i.val)

inductive Input : Call → Codec.State → Prop
  | length {x s} : Input (.length x) s
  | put {x s} (short : x.toNat < 16384) : Input (.put x) s
  | one {s} (a : UInt8) (first : s.bytes[16]?.join = some a) (low : a.toNat < 128) :
      Input .get s
  | two {s} (a b : UInt8) (first : s.bytes[16]?.join = some a) (high : 128 ≤ a.toNat)
      (second : s.bytes[17]?.join = some b) (low : b.toNat < 128) : Input .get s

def sp : Call → Nat | .length _ => 8 | _ => 72
def link : Call → Word | .length _ => 0x1234 | _ => 4096

def Ready (c : Call) (s : Codec.State) : Prop :=
  s.base = 0 ∧ 80 ≤ s.bytes.size ∧ Slot s (sp c) (link c) ∧ Input c s

/-- Entry registers for the same ABI as the executable sweep. -/
def entry (ip stackPtr di si : Word) : State where
  rip := ip
  regs := fun r => match r with
    | .rdi => di | .rsi => si | .rsp => stackPtr | _ => 0
  flags := ⟨none, none, none, none, none, none⟩

def start : Call → State
  | .length x => entry 0 8 x.toBitVec 0
  | .put x => entry 192 72 16 x.toBitVec
  | .get => entry 272 72 16 32

def execute (c : Call) (m : Memory) :=
  match c with
  | .length _ => run lengthImage (link c) 32 ⟨start c, m⟩
  | _ => run codecImage (link c) 16 ⟨start c, m⟩

def returned (c : Call) (s : State) : UInt64 :=
  match c with
  | .get => ((s.read .rax).toNat % 256).toUInt64
  | _ => eax s

inductive Access where
  | data (e : Codec.Event)
  | pop
  | invalid
  deriving DecidableEq, Repr

/-- Annotate ordinary accesses from the pre-load or post-store memory.
A RET is identified by the instruction and its full read descriptor. -/
def annotate (f : Frame) (e : MemEvent.Event) : Access :=
  if f.instr = .ret then
    if e = ⟨.load, 72, 8, false⟩ then .pop else .invalid
  else
    let tag := if e.addr = 32 ∧ e.size = 8 then some Codec.Tag.result
      else if (e.addr = 16 ∨ e.addr = 17) ∧ e.size = 1 then some Codec.Tag.buffer
      else none
    let access := match e.kind with
      | .load => some (Codec.Kind.load, f.before.memory)
      | .store => some (Codec.Kind.store, f.after.memory)
      | _ => none
    match tag, access with
    | some t, some (k, m) =>
      match Ext.loadN m (BitVec.ofNat 64 e.addr) e.size with
      | some v => if e.locked then .invalid else .data ⟨k, t, e.addr, e.size, v.toNat⟩
      | none => .invalid
    | _, _ => .invalid

def effects (f : Frame) := (MemEvent.extAccesses f.instr f.before.core f.size).map (annotate f)

/-- A relation on real physical memories. A successful run must pop the link,
preserve the backing extent, and account for every byte and access in order. -/
def Reports (c : Call) (s : Codec.State) (m : Memory) (n : UInt64)
    (t : Codec.State) (u : Memory) : Prop :=
  ∃ fs z, execute c m = some (fs, z) ∧ z.memory = u ∧
    z.core.rip = link c ∧ z.core.read .rsp = BitVec.ofNat 64 (sp c + 8) ∧
    returned c z.core = n ∧ Represents t u ∧ t.bytes.size = s.bytes.size ∧
    match c with
    | .length _ => accesses fs = [⟨.load, 8, 8, false⟩] ∧ t.events = s.events
    | _ => ∃ es, fs.flatMap effects = es.map Access.data ++ [.pop] ∧
        t.events.toList = s.events.toList ++ es

def native : Monotonicity.Machine Call := fun c s l y =>
  l = layout ∧ ∃ m n t u, Represents s m ∧ Reports c s m n t u ∧ y = .ok (n, t)

/-- Both choice branches and every successful prefix successor must be covered. -/
def Scoped : Program Call → Codec.State → Prop
  | .skip, _ => True
  | .call c, s => Ready c s
  | .choice p q, s => Scoped p s ∧ Scoped q s
  | .seq p q, s => Scoped p s ∧
      ∀ ns t, Monotonicity.spec p s layout (.ok (ns, t)) → Scoped q t

/-- The post-memory is reused exactly at the next entry. -/
inductive Threads : Program Call → Codec.State → Memory → List UInt64 → Codec.State → Memory → Prop
  | skip {s m} : Threads .skip s m [] s m
  | call {c s m n t u} (run : Reports c s m n t u) : Threads (.call c) s m [n] t u
  | left {p q s m ns t u} (run : Threads p s m ns t u) : Threads (.choice p q) s m ns t u
  | right {p q s m ns t u} (run : Threads q s m ns t u) : Threads (.choice p q) s m ns t u
  | seq {p q s m ns t u ms r v} (first : Threads p s m ns t u) (last : Threads q t u ms r v) :
      Threads (.seq p q) s m (ns ++ ms) r v

def Supported : Program Call → Prop
  | .skip | .call (.length _) | .call .get => True
  | .call (.put x) => x.toNat < 16384
  | .choice p q | .seq p q => Supported p ∧ Supported q

/-- A common domain closed under any mix of supported calls. Individual
calls require only their own link and only get requires an initialized input. -/
def common : Monotonicity.Domain := fun s l =>
  l = layout ∧ Ready .get s ∧ Slot s 8 0x1234

def witness : Codec.State :=
  { bytes := Array.ofFn fun i : Fin 80 =>
      if i.val = 8 then some 0x34 else if i.val = 9 then some 0x12
      else if i.val = 73 then some 16 else if i.val = 16 then some 128
      else if i.val < 18 || 72 ≤ i.val then some 0 else none }

/-- Pointwise behavior equality on all reached, admitted calls. -/
def Equivalent (target : Program Call → Monotonicity.Relation Monotonicity.Outcome) : Prop :=
  ∀ p s, Scoped p s → ∀ y, Monotonicity.runs native p s layout y ↔ target p s layout y

open VexGhidra

def rawVex := vexBridgeMachine Fixture.vexLengthBlocks Fixture.vexCodecShortBlocks 12 4

/-- Construct all four translated targets with the checked program converters.
A rejected conversion yields no machines. -/
def bridges : Except BridgeError (List (Monotonicity.Machine Call)) := do
  let lv ← ghidraLengthToVex code
  let lg ← vexToGhidraLengthPackets Fixture.vexLengthBlocks
  let lvgv ← ghidraLengthPacketsToVex lg
  let lgvg ← vexToGhidraLengthPackets lv
  let cv ← ghidraCodecToVex Codec.code
  let cg ← vexToGhidraCodecPackets Fixture.vexCodecShortBlocks
  let cvgv ← ghidraCodecPacketsToVex cg
  let cgvg ← vexToGhidraCodecPackets cv
  return [vexBridgeMachine lv cv budget Codec.budget,
    ghidraBridgeMachine (lengthPacketsToInstrs lg) (codecPacketsToInstrs cg) 13 5,
    vexBridgeMachine lvgv cvgv 13 5,
    ghidraBridgeMachine (lengthPacketsToInstrs lgvg) (codecPacketsToInstrs cgvg)
      (budget + 1) (Codec.budget + 1)]

end Silmaril.X86.SqliteVarint
