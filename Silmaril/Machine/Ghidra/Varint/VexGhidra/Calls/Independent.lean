module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.PCode

/-! Direct interpreter for normalized call p-code. Widths are in bits. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent
open Vex

abbrev Value := Nat × Nat × Codec.State

def read (g : Guest) (env : TempEnv) (m : Codec.State) : Operand → Except Fault Value
  | .literal v => if v < bitMod 64 then .ok (64,v,m) else .error (.badConst 64 v)
  | .slot (.reg r) => do return (64, ← g.read r 64, m)
  | .slot (.unique i) => do
    let (w,v) ← lookupTemp env i
    return (w,v,m)

inductive Word where
  | add | sub | equal

def Word.name : Word → String
  | .add => "Iop_Add64"
  | .sub => "Iop_Sub64"
  | .equal => "Iop_CmpEQ64"

def word (op : Word) (wa a wb b : Nat) : Except Fault (Nat × Nat) :=
  if wa = 64 ∧ wb = 64 then
    match op with
    | .add => .ok (64, Codec.Binary.INT_ADD.eval 8 a b)
    | .sub => .ok (64, Codec.Binary.INT_SUB.eval 8 a b)
    | .equal => .ok (1, Codec.Binary.INT_EQUAL.eval 8 a b)
  else .error (.unsupportedOp op.name 2)

def binary (op : Word) (g : Guest) (env : TempEnv) (m : Codec.State)
    (a b : Operand) : Except Fault Value := do
  let (wa,x,m₁) ← read g env m a
  let (wb,y,m₂) ← read g env m₁ b
  let (w,v) ← word op wa x wb y
  return (w,v,m₂)

def literal? : Operand → Option Nat
  | .literal v => some v
  | _ => none

/-- Delay the source until destination checks pass. RIP permits literal copies only. -/
def assign (ts : List Nat) (f : Frame) (dst : Slot) (imm : Option Nat)
    (src : Unit → Except Fault Value) : Except Fault Frame := do
  let (g,env,m) := f
  match dst with
  | .unique i =>
    let some width := ts[i]? | throw (.undeclaredTemp i)
    unless validWidth width do throw (.badWidth width)
    if (env.find? (·.1 == i)).isSome then throw (.redefinedTemp i)
    let (w,v,m') ← src ()
    unless w == width do throw (.typeMismatch width w)
    return (g,(i,w,v)::env,m')
  | .reg r =>
    if r == offRSP then
      let (w,v,m') ← src ()
      unless w == 64 do throw (.typeMismatch 64 w)
      return ({g with rsp := v},env,m')
    if r == offRIP then
      let some v := imm | throw .unsupportedIndirectRip
      if v < bitMod 64 then return ({g with rip := v},env,m)
      else throw (.badConst 64 v)
    let (w,v,m') ← src ()
    let g' ← g.write r w v
    return (g',env,m')

def data (l : Codec.Layout) (ts : List Nat) (f : Frame) (o : Op) : Except Fault Frame := do
  let (g,env,m) := f
  match o with
  | .IMARK p n d =>
    if d != 0 || n == 0 || n > 15 || p + n ≥ bitMod 64 then throw (.badMark p n d)
    return f
  | .abiHint .. => return f
  | .COPY d a => assign ts f d (literal? a) fun _ => read g env m a
  | .INT_ADD d a b => assign ts f d none fun _ => binary .add g env m a b
  | .INT_SUB d a b => assign ts f d none fun _ => binary .sub g env m a b
  | .INT_EQUAL d a b => assign ts f d none fun _ => binary .equal g env m a b
  | .LOAD i a =>
    let some width := ts[i]? | throw (.undeclaredTemp i)
    unless width == 64 do throw (.typeMismatch width 64)
    if (env.find? (·.1 == i)).isSome then throw (.redefinedTemp i)
    let (w,addr,m₁) ← read g env m a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (v,m₂) ← (loadWord l m₁ addr).mapError Fault.mem
    return (g,(i,64,v)::env,m₂)
  | .STORE a b =>
    let (w,addr,m₁) ← read g env m a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (n,v,m₂) ← read g env m₁ b
    unless n == 8 || n == 64 do throw (.badWidth n)
    let m₃ ← (Codec.store l m₂ addr (n / 8) v).mapError Fault.mem
    return (g,env,m₃)
  | .CBRANCH .. => throw .nonFinalExit

def terminal (t : Terminal) (ks : List Nat) (f : Frame) : Except Error Machine := do
  let (g,env,m) := f
  let (h,a) : Hint × Operand := match t with
    | .BRANCH p => (.jump,.literal p)
    | .BRANCHIND s => (.jump,.slot s)
    | .CALL p k => (.call k,.literal p)
    | .CALLIND s k => (.call k,.slot s)
    | .RETURN s => (.ret,.slot s)
  let (w,pc,m') ← (read g env m a).mapError Error.vex
  unless w == 64 && pc < bitMod 64 do throw (.vex .badNext)
  commit h pc ks g m'

def branch (pc i : Nat) (f : Frame) : Except Fault (Sum Frame Flow) := do
  let (g,env,m) := f
  unless pc < bitMod 64 do throw (.badConst 64 pc)
  let (w,v,m') ← read g env m (.slot (.unique i))
  unless w == 1 do throw (.typeMismatch 1 w)
  if v == 1 then return .inr (.next pc {g with rip := pc} m')
  return .inl (g,env,m')

def sequence (l : Codec.Layout) (ts ks : List Nat) (t : Terminal) :
    List Op → Frame → Except Error Machine
  | [], f => terminal t ks f
  | .CBRANCH pc i :: rest, f => do
    match ← (branch pc i f).mapError Error.vex with
    | .inl next => sequence l ts ks t rest next
    | .inr (.next _ g m) => return ⟨g,m,ks⟩
    | .inr (.done ..) => throw (.vex .badNext)
  | op :: rest, f => do
    let next ← (data l ts f op).mapError Error.vex
    sequence l ts ks t rest next

def step (l : Codec.Layout) (b : Code Terminal) (s : Machine) : Except Error Machine := do
  unless l.valid && b.pc == s.guest.rip && b.pc < bitMod 64 do throw .metadata
  sequence l b.slots s.expected b.last b.ops (s.guest, [], s.memory)

def execute (l : Codec.Layout) (bs : List (Code Terminal)) :=
  run fun pc s => (lookup Code.pc bs pc).bind fun b => step l b s

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent
