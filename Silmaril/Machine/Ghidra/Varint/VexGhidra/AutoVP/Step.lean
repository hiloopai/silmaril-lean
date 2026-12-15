module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.PCode

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode

structure Frame where
  guest : Guest
  caller : State
  unique : List (Nat × Nat) := []

def Frame.read (f : Frame) (a : Node) : Except Fault Nat :=
  match a.space with
  | "const" => .ok a.offset
  | "register" => f.guest.read a.offset a.bits
  | "unique" => match f.unique.lookup a.offset with
    | some v => .ok v
    | none => .error .badNext
  | _ => .error .badNext

def Frame.write (f : Frame) (a : Node) (v : Nat) : Except Fault Frame := do
  match a.space with
  | "unique" => return {f with unique := (a.offset,v)::f.unique}
  | "register" =>
    let g ← f.guest.write a.offset a.bits v
    return {f with guest := g}
  | _ => throw .badNext

def arithmetic (op : String) (w d a b : Nat) : Except Fault Nat :=
  match op with
  | "COPY" => .ok a
  | "BOOL_NEGATE" => .ok (if a == 0 then 1 else 0)
  | "SUBPIECE" => .ok (a / 256^b % bitMod (max 8 d))
  | "INT_ZEXT" => .ok (a % bitMod w)
  | "INT_SEXT" => .ok (if a < bitMod (w-1) then a else bitMod d - bitMod w + a)
  | "INT_ADD" => .ok ((a+b) % bitMod w)
  | "INT_SUB" => .ok ((a+bitMod w-b) % bitMod w)
  | "INT_MULT" => .ok ((a*b) % bitMod w)
  | "INT_AND" => .ok (a &&& b)
  | "INT_OR" => .ok (a ||| b)
  | "INT_XOR" => .ok (a ^^^ b)
  | "INT_LEFT" => .ok ((a * 2^b) % bitMod w)
  | "INT_RIGHT" => .ok (a / 2^b)
  | "INT_EQUAL" => .ok (if a == b then 1 else 0)
  | "INT_NOTEQUAL" => .ok (if a == b then 0 else 1)
  | "INT_LESS" => .ok (if a < b then 1 else 0)
  | "INT_LESSEQUAL" => .ok (if a ≤ b then 1 else 0)
  | "INT_SLESS" => .ok (if (BitVec.ofNat w a).toInt < (BitVec.ofNat w b).toInt then 1 else 0)
  | _ => .error .badNext

inductive Action where
  | advance (skip : Nat) (frame : Frame)
  | stop (flow : Flow)

def jump (f : Frame) (a : Node) : Action :=
  if a.space == "const" then .advance (a.offset-1) f
  else .stop (.next a.offset {f.guest with rip := a.offset} f.caller)

def step (l : Layout) (i : Op) (f : Frame) : Except Fault Action := do
  match i.opcode,i.out,i.inputs with
  | "BRANCH",none,[a] => return jump f a
  | "CBRANCH",none,[a,c] =>
    let v ← f.read c
    return if v != 0 then jump f a else .advance 0 f
  | "RETURN",none,[_] => return .stop (.done f.guest f.caller)
  | "CALLOTHER",none,[id] =>
    if id.offset == 0 then throw (i.fault.getD .badNext) else throw .badNext
  | "CALLOTHER",none,[id,w,b] =>
    unless id.offset == 1 do throw .badNext
    let n ← f.read b
    unless n < w.offset do throw (.shiftOutOfRange w.offset n)
    return .advance 0 f
  | "CALLOTHER",some u,[id,c,o,a,b,_] =>
    unless id.offset == 2 do throw .badNext
    let flags ← evalFlags (← f.read o) (← f.read a) (← f.read b)
    let yes ← evalCondCode (← f.read c) flags
    return .advance 0 (← f.write u (if yes then 1 else 0))
  | "LOAD",some u,[_,a] =>
    match Codec.load l f.caller (← f.read a) with
    | .error e => throw (.mem e)
    | .ok (v,s) => return .advance 0 (← Frame.write {f with caller := s} u v)
  | "STORE",none,[_,a,v] =>
    match Codec.store l f.caller (← f.read a) (v.bits/8) (← f.read v) with
    | .error e => throw (.mem e)
    | .ok s => return .advance 0 {f with caller := s}
  | op,some u,a::bs =>
    let b ← match bs with
      | [] => pure 0
      | [b] => f.read b
      | _ => throw .badNext
    let v ← arithmetic op a.bits u.bits (← f.read a) b
    return .advance 0 (← f.write u v)
  | _,_,_ => throw .badNext

def walk (l : Layout) : List Op → Frame → Except Fault Flow
  | [],_ => .error .badNext
  | i::is,f => do
    match ← step l i f with
    | .stop v => return v
    | .advance n h => walk l (is.drop n) h
termination_by is _ => is.length

def execute (bs : List (Nat × List Op)) (l : Layout) :
    Nat → Nat → Guest → State → Except Fault (Guest × State)
  | 0,_,_,_ => .error .exhausted
  | n+1,pc,g,s => do
    let some b := bs.find? (·.1 == pc) | throw (.badPC pc)
    match ← walk l b.2 ⟨g,s,[]⟩ with
    | .done h u => return (h,u)
    | .next a h u => execute bs l n a h u

/-- Global backend obligation, independent of any particular source program. -/
def Task.allocation : Prop :=
  ∀ (m : Mode) (l : Layout) (b : Raw.Block) (g : Guest) (s : State),
    walk l (compile m b) ⟨g,s,[]⟩ = run m l b.types (code b) g [] s []

def canonicalLiterals : Code → Prop
  | [] => True
  | .literal w v :: k => (w = 1 → v < 2) ∧ canonicalLiterals k
  | _ :: k => canonicalLiterals k
