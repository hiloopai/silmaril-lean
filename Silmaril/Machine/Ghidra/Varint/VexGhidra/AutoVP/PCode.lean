module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Defs

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode

structure Node where
  space : String
  offset : Nat
  bits : Nat
  deriving DecidableEq, Repr

def constant (w v : Nat) : Node := ⟨"const",v,w⟩
def reg (o w : Nat) : Node := ⟨"register",o,w⟩
def dest (pc : Nat) : Node := ⟨"ram",pc,64⟩

structure Op where
  opcode : String
  out : Option Node
  inputs : List Node
  fault : Option Fault := none
  deriving DecidableEq, Repr

def emit (op : String) (out : Node) (xs : List Node) : Op :=
  ⟨op,some out,xs,none⟩

def effect (op : String) (xs : List Node) : Op := ⟨op,none,xs,none⟩

def trap (f : Fault) : List Op := [⟨"CALLOTHER",none,[constant 32 0],some f⟩]

def binary (n : String) : String :=
  if n.startsWith "Iop_CmpLT" then if n == "Iop_CmpLT32S" || n == "Iop_CmpLT64S" then "INT_SLESS" else "INT_LESS"
  else if n.startsWith "Iop_CmpLE" then "INT_LESSEQUAL"
  else if n.startsWith "Iop_CmpEQ" then "INT_EQUAL"
  else if n.startsWith "Iop_CmpNE" then "INT_NOTEQUAL"
  else if n.startsWith "Iop_Add" then "INT_ADD"
  else if n.startsWith "Iop_Sub" then "INT_SUB"
  else if n.startsWith "Iop_Mul" then "INT_MULT"
  else if n.startsWith "Iop_And" then "INT_AND"
  else if n.startsWith "Iop_Or" then "INT_OR"
  else if n.startsWith "Iop_Xor" then "INT_XOR"
  else if n.startsWith "Iop_Shl" then "INT_LEFT"
  else "INT_RIGHT"

def scalar (n : String) (u : Node) : List Node → List Op
  | [a] =>
    if n == "Iop_Not1" then [emit "BOOL_NEGATE" u [a]]
    else if n == "Iop_Not64" then
      -- Guest slots can contain oversized naturals. Discard high bits before complementing.
      let mask := constant 64 (bitMod 64 - 1)
      [emit "INT_AND" u [a,mask], emit "INT_XOR" u [u,mask]]
    else if u.bits == 1 then
      [emit "SUBPIECE" u [a,constant 32 0], emit "INT_AND" u [u,constant 8 1]]
    else if u.bits < a.bits then [emit "SUBPIECE" u [a,constant 32 0]]
    else if a.bits == 1 && u.bits == 8 then [emit "COPY" u [a]]
    else [emit (if n == "Iop_8Sto32" || n == "Iop_8Sto64" || n == "Iop_32Sto64" then "INT_SEXT" else "INT_ZEXT") u [a]]
  | [a,b] =>
    let op := binary n
    let guard := if op == "INT_LEFT" || op == "INT_RIGHT" then
      [effect "CALLOTHER" [constant 32 1,constant 8 a.bits,b]] else []
    guard ++ [emit op u [a,b]]
  | xs => trap (.unsupportedOp n xs.length)

abbrev Temps := List (Nat × Node)

def slot (k : Code) (w : Nat) : Node := ⟨"unique",8*k.length,w⟩

/-- Static stack entries name disjoint unique slots or constants. -/
def allocate (m : Mode) (ts : List Nat) : Code → Temps → List (List Node) → List Op
  | .trap f :: _,_,_ => trap f
  | .literal w v :: k,t,x => allocate m ts k t ([constant w v]::x)
  | .read o w :: k,t,x =>
    match Guest.read {} o w with
    | .error f => trap f
    | .ok _ => emit "COPY" (slot k w) [reg o w] :: allocate m ts k t ([slot k w]::x)
  | .fetch i :: k,t,x =>
    match t.lookup i with
    | none => trap (.undefinedTemp i)
    | some v => allocate m ts k t ([v]::x)
  | .nil :: k,t,x => allocate m ts k t ([]::x)
  | .cons :: k,t,vs::[v]::x => allocate m ts k t ((v::vs)::x)
  | .alu n :: k,t,vs::x =>
    match evalOp n (vs.map fun a => (a.bits,0)) with
    | .error f => trap f
    | .ok (w,_) => scalar n (slot k w) vs ++ allocate m ts k t ([slot k w]::x)
  | .helper n w :: k,t,vs::x =>
    if n == "amd64g_calculate_condition" && w == 64 && vs.map Node.bits == [64,64,64,64,64] then
      emit "CALLOTHER" (slot k w) (constant 32 2 :: vs) :: allocate m ts k t ([slot k w]::x)
    else trap (.unsupportedCCall n w vs.length)
  | .memory e w :: k,t,x =>
    if e != .le then trap .unsupportedEndian
    else if m != .withMemory then trap .unsupportedMemoryOp
    else if w != 8 then trap (.badWidth w)
    else allocate m ts k t x
  | .width w :: k,t,[a]::x =>
    if a.bits == w then allocate m ts k t ([a]::x) else trap (.typeMismatch w a.bits)
  | .load :: k,t,[a]::x =>
    emit "LOAD" (slot k 8) [constant 32 0,a] :: allocate m ts k t ([slot k 8]::x)
  | .select :: k,t,[f]::[v]::[c]::x =>
    if v.bits != f.bits then trap (.typeMismatch v.bits f.bits)
    else
      let u := slot k v.bits
      [emit "COPY" u [v], effect "CBRANCH" [constant 32 2,c], emit "COPY" u [f]] ++
        allocate m ts k t ([u]::x)
  | .declare i :: k,t,x =>
    match ts[i]? with
    | none => trap (.undeclaredTemp i)
    | some w =>
      if !validWidth w then trap (.badWidth w)
      else if (t.lookup i).isSome then trap (.redefinedTemp i)
      else allocate m ts k t ([constant w 0]::x)
  | .save i :: k,t,[v]::[d]::x =>
    if v.bits != d.bits then trap (.typeMismatch d.bits v.bits)
    else allocate m ts k ((i,v)::t) x
  | .write o :: k,t,[v]::x =>
    match Guest.write {} o v.bits 0 with
    | .error f => trap f
    | .ok _ => emit "COPY" (reg o v.bits) [v] :: allocate m ts k t x
  | .rip pc :: k,t,x => emit "COPY" (reg offRIP 64) [constant 64 pc] :: allocate m ts k t x
  | .store :: k,t,[v]::[a]::x =>
    if v.bits == 8 || v.bits == 64 then
      effect "STORE" [constant 32 0,a,v] :: allocate m ts k t x
    else trap (.badWidth v.bits)
  | .cbranch pc :: k,t,[v]::x => effect "CBRANCH" [dest pc,v] :: allocate m ts k t x
  | .branch pc :: _,_,_ => [effect "BRANCH" [dest pc]]
  | .fresh64 i :: k,t,x =>
    match checkRetTemp ts (t.map fun p => (p.1,p.2.bits,0)) i with
    | .error f => trap f
    | .ok _ => allocate m ts k t x
  | .ret :: _,_,_ => [effect "RETURN" [constant 64 0]]
  | _,_,_ => trap .badNext

def compile (m : Mode) (b : Raw.Block) : List Op := allocate m b.types (code b) [] []

def program (m : Mode) (bs : List Raw.Block) : List (Nat × List Op) :=
  bs.map fun b => (b.address,compile m b)

/-- Byte-sized raw p-code wire format. Fault payloads remain in an indexed side table. -/
def Node.wire (a : Node) : String :=
  s!"{a.space}:{a.offset}:{max 1 (a.bits / 8)}"

def wire (ops : List Op) : String × List (Option Fault) :=
  (String.intercalate "\n" (ops.map fun i =>
    String.intercalate " " ([i.opcode,(i.out.map Node.wire).getD "-"] ++ i.inputs.map Node.wire)),
   ops.map Op.fault)

/-- Check a source-free decoder by recompilation. The equality proof is erased. -/
def checkedInverse (m : Mode) (decode : List (Nat × List Op) → Option (List Raw.Block))
    (image : List (Nat × List Op)) :
    Option {bs : List Raw.Block // program m bs = image} := do
  let bs ← decode image
  if h : program m bs = image then return ⟨bs,h⟩ else none
