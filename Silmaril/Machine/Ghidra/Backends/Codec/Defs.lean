module

public import Silmaril.Machine.Ghidra.Backends.CFG
public import Silmaril.Machine.Ghidra.Backends.Codec.Bounds.Defs
public import Silmaril.Machine.Ghidra.Backends.Codec.Scalar.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Defs

/-! Lower the SQLite codec packets to a CFG with explicit data accesses.
The model uses Sail bitvectors for scalar arithmetic and the public codec
memory contract for data. Every block gets fresh unique-space cells. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends.Codec

open Varint.Codec

inductive Action where
  | unary (op : Unary) (dst a : Varnode)
  | binary (op : Binary) (dst a b : Varnode)
  | load (dst addr : Varnode)
  | store (addr src : Varnode)
  deriving Repr, DecidableEq

abbrev Packet := Block Action Varnode
abbrev Graph := List Packet

def splitOps (dst : Nat) : List Op → Except Fault (List Action × Exit Varnode)
  | [] => .ok ([], .jump dst)
  | .unary op d a :: rest =>
    (splitOps dst rest).map fun (body, e) => (.unary op d a :: body, e)
  | .binary op d a b :: rest =>
    (splitOps dst rest).map fun (body, e) => (.binary op d a b :: body, e)
  | .LOAD_RAM d a :: rest =>
    (splitOps dst rest).map fun (body, e) => (.load d a :: body, e)
  | .STORE_RAM a v :: rest =>
    (splitOps dst rest).map fun (body, e) => (.store a v :: body, e)
  | [.CBRANCH target cond] => .ok ([], .branch cond target dst)
  | [.BRANCH target] => .ok ([], .jump target)
  | _ => .error .unsupported

def splitInstr (i : Instr) : Except Fault Packet :=
  match i.ops with
  | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
    .ok ⟨i.pc, [], .ret⟩
  | _ => (splitOps (i.pc + i.size) i.ops).map fun (body, e) => ⟨i.pc, body, e⟩

def splitImage : List Instr → Except Fault Graph
  | [] => .ok []
  | i :: rest => do return (← splitInstr i) :: (← splitImage rest)

/-- Production admission includes every operation, branch and padding byte. -/
def lower (p : List Instr) : Except Fault Graph := do
  splitImage (← decode p)

/-- Regression path only. A well-typed semantic edit need not be the fixture. -/
def lowerEdits (p : List Instr) : Except Fault Graph := do
  validate p
  splitImage p

def runBody (l : Layout) (e : Exit Varnode) : List Action → Scratch → State → Except Fault Flow
  | [], s, caller =>
    match e with
    | .ret => .ok (.done s.regs caller)
    | .jump dst => .ok (.next dst s.regs caller)
    | .branch cond yes no => do
      unless cond.size == 1 do throw .badWidth
      let v ← s.read cond
      return .next (if v = 0 then no else yes) s.regs caller
  | .unary op d a :: rest, s, caller => do
    unless op.widths d.size a.size do throw .badWidth
    let v := Scalar.unary op d.size a.size (← s.read a)
    runBody l e rest (← s.write d v) caller
  | .binary op d a b :: rest, s, caller => do
    unless op.widths d.size a.size b.size do throw .badWidth
    let v := Scalar.binary op a.size (← s.read a) (← s.read b)
    runBody l e rest (← s.write d v) caller
  | .load d addr :: rest, s, caller => do
    unless d.size == 1 && addr.size == 8 do throw .badWidth
    let (v, caller) ← load l caller (← s.read addr)
    runBody l e rest (← s.write d v) caller
  | .store addr src :: rest, s, caller => do
    unless addr.size == 8 do throw .badWidth
    let caller ← store l caller (← s.read addr) src.size (← s.read src)
    runBody l e rest s caller

def unpack : Flow → Option Nat × (Regs × State)
  | .done r s => (none, r, s)
  | .next dst r s => (some dst, r, s)

def sourceStep (p : List Instr) (l : Layout) (pc : Nat) (s : Regs × State) :
    Except Fault (Option Nat × (Regs × State)) :=
  match p.find? (·.pc == pc) with
  | none => .error .badPC
  | some i => (i.step l s.1 s.2).map unpack

def targetStep (g : Graph) (l : Layout) (pc : Nat) (s : Regs × State) :
    Except Fault (Option Nat × (Regs × State)) :=
  match g.find? (·.pc == pc) with
  | none => .error .badPC
  | some b => (runBody l b.exit b.body ⟨s.1, []⟩ s.2).map unpack

def call (step : Layout → Nat → Regs × State → Except Fault (Option Nat × (Regs × State)))
    (entry : Entry) (l : Layout) (x : UInt64) (s : State) (fuel : Nat) :
    Run Fault (Regs × State) :=
  if l.valid then walk (step l) .exhausted fuel entry.pc (initial entry l x, s)
  else ⟨.error .badLayout, []⟩

def source (p : List Instr) := call (sourceStep p)

def interpret (g : Graph) := call (targetStep g)

/-- Only the first diagnostic is returned on failure. The trace of completed
instructions is available separately for differential checks. -/
def observe (entry : Entry) (result : Run Fault (Regs × State)) : Except Fault (UInt64 × State) :=
  result.result.map fun (r, s) => (returned entry r, s)

/-- Check the entire lift before inspecting the layout or spending fuel. -/
def runChecked (raw : List Instr) (entry : Entry) (l : Layout) (x : UInt64)
    (s : State) (fuel : Nat := budget) : Except Fault (UInt64 × State) := do
  observe entry (interpret (← lower raw) entry l x s fuel)

set_option maxRecDepth 8192 in
/-- The graph contains all three entries and the public put's tail jump. -/
def codecCFG : Graph := (splitImage code).toOption.get (by rfl)

end Silmaril.Machine.Ghidra.Backends.Codec
