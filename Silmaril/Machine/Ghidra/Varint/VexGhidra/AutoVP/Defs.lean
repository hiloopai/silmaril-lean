module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)

abbrev Value := Nat × Nat
abbrev Stack := List (List Value)

/-- Linear register-allocation IR. Lists group scalar operands, never code. -/
inductive Inst where
  | trap (f : Fault)
  | literal (w v : Nat)
  | read (o w : Nat)
  | fetch (i : Nat)
  | nil
  | cons
  | alu (name : String)
  | helper (name : String) (w : Nat)
  | memory (e : Endian) (w : Nat)
  | width (w : Nat)
  | load
  | select
  | declare (i : Nat)
  | save (i : Nat)
  | write (o : Nat)
  | rip (pc : Nat)
  | store
  | cbranch (pc : Nat)
  | branch (pc : Nat)
  | fresh64 (i : Nat)
  | ret

abbrev Code := List Inst

def run (m : Mode) (l : Layout) (ts : List Nat) :
    Code → Guest → TempEnv → State → Stack → Except Fault Flow
  | .trap f :: _, _, _, _, _ => .error f
  | .literal w v :: k, g,t,s,x => run m l ts k g t s ([(w,v)] :: x)
  | .read o w :: k,g,t,s,x => do
    let v ← g.read o w
    run m l ts k g t s ([(w,v)] :: x)
  | .fetch i :: k,g,t,s,x => do
    let v ← lookupTemp t i
    run m l ts k g t s ([v] :: x)
  | .nil :: k,g,t,s,x => run m l ts k g t s ([] :: x)
  | .cons :: k,g,t,s,vs :: [v] :: x => run m l ts k g t s ((v :: vs) :: x)
  | .alu n :: k,g,t,s,vs :: x => do
    let v ← evalOp n vs
    run m l ts k g t s ([v] :: x)
  | .helper n w :: k,g,t,s,vs :: x => do
    let v ← evalCCall n w vs
    run m l ts k g t s ([v] :: x)
  | .memory e w :: k,g,t,s,x => do
    unless e == .le do throw .unsupportedEndian
    unless m == .withMemory do throw .unsupportedMemoryOp
    unless w == 8 do throw (.badWidth w)
    run m l ts k g t s x
  | .width w :: k,g,t,s,[(a,v)] :: x => do
    unless a == w do throw (.typeMismatch w a)
    run m l ts k g t s ([(a,v)] :: x)
  | .load :: k,g,t,s,[(_,a)] :: x =>
    match Codec.load l s a with
    | .ok (v,u) => run m l ts k g t u ([(8,v)] :: x)
    | .error f => .error (.mem f)
  | .select :: k,g,t,s,[(fw,f)] :: [(tw,v)] :: [(cw,c)] :: x => do
    unless tw == fw do throw (.typeMismatch tw fw)
    run m l ts k g t s ([(tw,if (if cw == 1 then c == 1 else c != 0) then v else f)] :: x)
  | .declare i :: k,g,t,s,x => do
    let some w := ts[i]? | throw (.undeclaredTemp i)
    unless validWidth w do throw (.badWidth w)
    if (t.find? (·.1 == i)).isSome then throw (.redefinedTemp i)
    run m l ts k g t s ([(w,0)] :: x)
  | .save i :: k,g,t,s,[(w,v)] :: [(d,_)] :: x => do
    unless w == d do throw (.typeMismatch d w)
    run m l ts k g ((i,w,v)::t) s x
  | .write o :: k,g,t,s,[(w,v)] :: x => do
    let h ← g.write o w v
    run m l ts k h t s x
  | .rip pc :: k,g,t,s,x => run m l ts k {g with rip := pc} t s x
  | .store :: k,g,t,s,[(w,v)] :: [(_,a)] :: x => do
    unless w == 8 || w == 64 do throw (.badWidth w)
    match Codec.store l s a (w / 8) v with
    | .ok u => run m l ts k g t u x
    | .error f => .error (.mem f)
  | .cbranch pc :: k,g,t,s,[(cw,v)] :: x =>
    if (if cw == 1 then v == 1 else v != 0) then .ok (.next pc {g with rip := pc} s) else run m l ts k g t s x
  | .branch pc :: _,g,_,s,_ => .ok (.next pc {g with rip := pc} s)
  | .fresh64 i :: k,g,t,s,x => do
    checkRetTemp ts t i
    run m l ts k g t s x
  | .ret :: _,g,_,s,_ => .ok (.done g s)
  | _,_,_,_,_ => .error .badNext

mutual
def expr : Raw.Expr → Code → Code
  | .const w v,k =>
    if validWidth w then
      if v < bitMod w then .literal w v :: k else [.trap (.badConst w v)]
    else [.trap (.badWidth w)]
  | .get o w,k => .read o w :: k
  | .tmp i,k => .fetch i :: k
  | .op n es,k => args es (.alu n :: k)
  | .ccall n w es,k => args es (.helper n w :: k)
  | .load e w a,k => .memory e w :: expr a (.width 64 :: .load :: k)
  | .ite c a b,k => expr c (.width 1 :: expr a (expr b (.select :: k)))
  | .opaque tag _,_ => [.trap (.opaqueNode tag)]

def args : List Raw.Expr → Code → Code
  | [],k => .nil :: k
  | e :: es,k => expr e (args es (.cons :: k))
end

def body : List Raw.Stmt → Code → Code
  | [],k => k
  | .mark a n d :: ss,k =>
    if d != 0 || n == 0 || n > 15 || a + n ≥ bitMod 64 then [.trap (.badMark a n d)]
    else body ss k
  | .wrTmp i e :: ss,k => .declare i :: expr e (.save i :: body ss k)
  | .put o e :: ss,k =>
    if o == offRIP then
      match e with
      | .const 64 v => if v < bitMod 64 then .rip v :: body ss k else [.trap (.badConst 64 v)]
      | _ => [.trap .unsupportedIndirectRip]
    else expr e (.write o :: body ss k)
  | .store en a v :: ss,k =>
    .memory en 8 :: expr a (.width 64 :: expr v (.store :: body ss k))
  | [.exit e pc j o],k =>
    if j == "Ijk_Boring" && o == offRIP then
      if pc < bitMod 64 then expr e (.width 1 :: .cbranch pc :: k)
      else [.trap (.badConst 64 pc)]
    else [.trap (.badExit j o)]
  | .exit .. :: _,_ => [.trap .nonFinalExit]
  | .abiHint .. :: _,_ => [.trap .badRet]
  | .opaque tag _ :: _,_ => [.trap (.opaqueNode tag)]

def code (b : Raw.Block) : Code := Id.run do
  unless b.ipOffset == offRIP do return [.trap (.badExit b.jumpKind b.ipOffset)]
  if b.jumpKind == "Ijk_Ret" then
    let (ss, some r) := splitRetSuffix b.statements | return [.trap .badRet]
    let .tmp i := b.next | return [.trap .badRet]
    unless i == r.tRet do return [.trap .badRet]
    return body ss [.fresh64 r.tRsp, .fresh64 r.tRet, .fresh64 r.tNewRsp, .fresh64 r.tRed, .ret]
  else if b.jumpKind == "Ijk_Boring" then
    let .const 64 pc := b.next | return [.trap .badNext]
    unless pc < bitMod 64 do return [.trap (.badConst 64 pc)]
    return body b.statements [.branch pc]
  else return [.trap (.badExit b.jumpKind b.ipOffset)]

structure Block where
  address : Nat
  types : List Nat
  instructions : Code

def lower (b : Raw.Block) : Block := ⟨b.address,b.types,code b⟩

def execute (m : Mode) (bs : List Block) (l : Layout) :
    Nat → Nat → Guest → State → Except Fault (Guest × State)
  | 0,_,_,_ => .error .exhausted
  | n+1,pc,g,s => do
    let some b := bs.find? (·.address == pc) | throw (.badPC pc)
    match ← run m l b.types b.instructions g [] s [] with
    | .done h u => return (h,u)
    | .next a h u => execute m bs l n a h u
