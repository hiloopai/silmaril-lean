module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Scalar

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat
open Vex
open AutoVP.PCode (Frame Action Node Op)
open Codec (Layout State)

def operand (a : Node) : E :=
  match a.space with
  | "const" => .const a.bits a.offset
  | "register" => .get a.offset a.bits
  | "unique" => .tmp (a.offset+3)
  | _ => .ccall "flat_invalid" 0 []

def read (f : Frame) : E → Except Fault Nat
  | .const _ x => .ok x
  | .get o w => f.guest.read o w
  | .tmp (i+3) => match f.unique.lookup i with
    | some v => .ok v
    | none => .error .badNext
  | _ => .error .badNext

inductive Edge where
  | forward (skip : Nat)
  | external (pc : Nat)
  deriving Repr

def edge (a : Node) : Edge :=
  if a.space == "const" then .forward (a.offset-1) else .external a.offset

def follow (f : Frame) : Edge → Action
  | .forward n => .advance n f
  | .external t => .stop (.next t {f.guest with rip := t} f.caller)

/-- A label has straight-line VEX statements and an explicit graph transfer. -/
inductive Label where
  | stmt (width : Nat) (s : S) (next : Label)
  | branch (target : Edge)
  | exit (guard : E) (taken : Edge)
  | ret
  | trap (reason : Fault)
  deriving Repr

def advance : Label := .branch (.forward 0)

def commit (u : Node) : Label :=
  match u.space with
  | "register" => .stmt u.bits (.put u.offset (.tmp 2)) advance
  | "unique" => .stmt u.bits (.wrTmp (u.offset+3) (.tmp 2)) advance
  | _ => .trap .badNext

def bind (i w : Nat) (x : E) (k : Label) : Label := .stmt w (.wrTmp i x) k

def alu (op : String) (u a : Node) (bs : List Node) : Label :=
  let k := bind 1 a.bits (operand a)
    (bind 2 a.bits (scalar op a.bits u.bits) (commit u))
  match bs with
  | [] => bind 0 a.bits (.const a.bits 0) k
  | [b] => bind 0 b.bits (operand b) k
  | _ => .trap .badNext

def lower (i : Op) : Label :=
  match i.opcode,i.out,i.inputs with
  | "BRANCH",none,[a] => .branch (edge a)
  | "CBRANCH",none,[a,c] => .exit (operand c) (edge a)
  | "RETURN",none,[_] => .ret
  | "CALLOTHER",none,[id] =>
    .trap (if id.offset == 0 then i.fault.getD .badNext else .badNext)
  | "CALLOTHER",none,[id,w,b] =>
    if id.offset == 1 then
      bind 2 w.offset (.ccall "flat_check_shift" 1 [operand b]) advance
    else .trap .badNext
  | "CALLOTHER",some u,[id,c,o,a,b,_] =>
    if id.offset == 2 then
      bind 2 1 (.ccall "flat_condition" 1 [operand o,operand a,operand b,operand c]) (commit u)
    else .trap .badNext
  | "LOAD",some u,[_,a] => bind 2 8 (.load .le 8 (operand a)) (commit u)
  | "STORE",none,[_,a,v] => .stmt v.bits (.store .le (operand a) (operand v)) advance
  | op,some u,a::bs => alu op u a bs
  | _,_,_ => .trap .badNext

def put (f : Frame) (o w v : Nat) : Except Fault Frame := do
  if o == offRIP then return {f with guest := {f.guest with rip := v}}
  let g ← f.guest.write o w v
  return {f with guest := g}

/-- Evaluate a result expression before continuing, threading load effects. -/
def result (l : Layout) (f : Frame) (w a b : Nat) (x : E)
    (k : Frame → Nat → Except Fault Action) : Except Fault Action := do
  match x with
  | .load .le 8 addr =>
    match Codec.load l f.caller (← read f addr) with
    | .error e => throw (.mem e)
    | .ok (v,s) => k {f with caller := s} v
  | .ccall "flat_check_shift" 1 [count] =>
    let n ← read f count
    unless n < w do throw (.shiftOutOfRange w n)
    k f 0
  | .ccall "flat_condition" 1 [o,x,y,c] =>
    let flags ← evalFlags (← read f o) (← read f x) (← read f y)
    let yes ← evalCondCode (← read f c) flags
    k f (if yes then 1 else 0)
  | _ => k f (← compute w a b x)

def run (l : Layout) : Label → Frame → Nat → Nat → Nat → Except Fault Action
  | .branch t,f,_,_,_ => .ok (follow f t)
  | .exit c t,f,_,_,_ => do
    return if (← read f c) != 0 then follow f t else .advance 0 f
  | .ret,f,_,_,_ => .ok (.stop (.done f.guest f.caller))
  | .trap e,_,_,_,_ => .error e
  | .stmt _ (.wrTmp 0 x) k,f,a,_,v => do run l k f a (← read f x) v
  | .stmt _ (.wrTmp 1 x) k,f,_,b,v => do run l k f (← read f x) b v
  | .stmt w (.wrTmp 2 x) k,f,a,b,_ => result l f w a b x (fun h v => run l k h a b v)
  | .stmt _ (.wrTmp (i+3) (.tmp 2)) k,f,a,b,v =>
    run l k {f with unique := (i,v)::f.unique} a b v
  | .stmt w (.put o (.tmp 2)) k,f,a,b,v => do run l k (← put f o w v) a b v
  | .stmt w (.store .le addr x) k,f,a,b,v => do
    match Codec.store l f.caller (← read f addr) (w/8) (← read f x) with
    | .error e => throw (.mem e)
    | .ok s => run l k {f with caller := s} a b v
  | _,_,_,_,_ => .error .badNext

def walk (l : Layout) : List Label → Frame → Except Fault Flow
  | [],_ => .error .badNext
  | i::is,f => do
    match ← run l i f 0 0 0 with
    | .stop v => return v
    | .advance n h => walk l (is.drop n) h
termination_by is _ => is.length

def block (p : Nat × List Op) : Nat × List Label := (p.1,p.2.map lower)

def execute (bs : List (Nat × List Label)) (l : Layout) :
    Nat → Nat → Guest → State → Except Fault (Guest × State)
  | 0,_,_,_ => .error .exhausted
  | n+1,pc,g,s => do
    let some b := bs.find? (·.1 == pc) | throw (.badPC pc)
    match ← walk l b.2 ⟨g,s,[]⟩ with
    | .done h u => return (h,u)
    | .next a h u => execute bs l n a h u

def roundTrip (m : Mode) (bs : List Raw.Block) : List (Nat × List Label) :=
  (AutoVP.PCode.program m bs).map block
