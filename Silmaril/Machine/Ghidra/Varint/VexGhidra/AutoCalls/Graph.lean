module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Flat
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Defs

/-! Source-free inverse into the AutoFlat VEX label graph with monitored transfers. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Graph
open Vex
open AutoVP.PCode (Frame Action)

inductive Label where
  | ordinary (code : AutoFlat.Label)
  | effect (stmt : Raw.Stmt) (next : AutoFlat.Label)
  | transfer (kind : Calls.Hint) (width : Nat) (pc : Raw.Expr)
  | reject (error : Calls.Error)

def lower : Instruction → Label
  | .inl i => .ordinary (AutoFlat.lower i)
  | .inr (.rsp a) => .effect (.put offRSP (AutoFlat.operand a)) AutoFlat.advance
  | .inr (.word u a) =>
    .effect (.wrTmp 2 (.load .le 64 (AutoFlat.operand a))) (AutoFlat.commit u)
  | .inr (.terminal h a) => .transfer h a.bits (AutoFlat.operand a)
  | .inr (.reject e) => .reject e

/-- The two additional effects feed AutoFlat's normal label continuation. -/
def effect (l : Codec.Layout) (f : Frame) (s : Raw.Stmt) (next : AutoFlat.Label) :
    Except Fault Action := do
  match s with
  | .put r src =>
    unless r == offRSP do throw .badNext
    let v ← AutoFlat.read f src
    AutoFlat.run l next { f with guest := { f.guest with rsp := v } } 0 0 0
  | .wrTmp 2 (.load .le 64 addr) =>
    let a ← AutoFlat.read f addr
    let (v,m) ← (Calls.loadWord l f.caller a).mapError Fault.mem
    AutoFlat.run l next { f with caller := m } 0 0 v
  | _ => throw .badNext

def walk (l : Codec.Layout) (ks : List Nat) : List Label → Frame → Except Calls.Error Calls.Machine
  | [], _ => .error (.vex .badNext)
  | .reject e :: _, _ => .error e
  | .transfer h w a :: _, f => do
    let pc ← (AutoFlat.read f a).mapError Calls.Error.vex
    target h w pc ks f.guest f.caller
  | label :: rest, f => do
    let action := match label with
      | .ordinary i => AutoFlat.run l i f 0 0 0
      | .effect s k => effect l f s k
      | _ => .error .badNext
    match ← action.mapError Calls.Error.vex with
    | .advance n h => walk l ks (rest.drop n) h
    | .stop (.next _ g m) => return ⟨g,m,ks⟩
    | .stop (.done ..) => throw (.vex .badNext)
termination_by labels _ => labels.length

structure Block where
  address : Nat
  labels : List Label

def block (b : AutoCalls.Block) : Block := ⟨b.address, b.ops.map lower⟩

def ofFlat (bs : List AutoCalls.Block) := bs.map block
def roundTrip (bs : List Calls.Block) := ofFlat (toPCode bs)

def step (l : Codec.Layout) (b : Block) (s : Calls.Machine) : Except Calls.Error Calls.Machine := do
  unless l.valid && b.address == s.guest.rip && b.address < bitMod 64 do throw .metadata
  walk l s.expected b.labels ⟨s.guest,s.memory,[]⟩

def execute (l : Codec.Layout) (bs : List Block) :=
  Calls.run fun pc s => (Calls.lookup Block.address bs pc).bind fun b => step l b s

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Graph
