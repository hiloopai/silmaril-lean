module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step

/-! Flat p-code with the Calls register, word access and continuation profile. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls
open Vex AutoVP.PCode

/-- These distinguished forms export to standard p-code plus a monitor side table. -/
inductive Special where
  | rsp (src : Node)
  | word (out addr : Node)
  | terminal (hint : Calls.Hint) (src : Node)
  | reject (error : Calls.Error)

abbrev Instruction := Sum Op Special

def Special.raw : Special → Op
  | .rsp a => emit "COPY" (reg offRSP 64) [a]
  | .word u a => emit "LOAD" u [constant 32 0,a]
  | .terminal .jump a =>
    if a.space == "const" then effect "BRANCH" [dest a.offset]
    else effect "BRANCHIND" [a]
  | .terminal (.call _) a =>
    if a.space == "const" then effect "CALL" [dest a.offset]
    else effect "CALLIND" [a]
  | .terminal .ret a => effect "RETURN" [a]
  | .reject _ => effect "CALLOTHER" [constant 32 3]

def raw (i : Instruction) : Op := i.elim id Special.raw

def walk (l : Codec.Layout) (ks : List Nat) : List Instruction → Frame → Except Calls.Error Calls.Machine
  | [],_ => .error (.vex .badNext)
  | .inl i :: is,f => do
    match ← (AutoVP.PCode.step l i f).mapError Calls.Error.vex with
    | .advance n h => walk l ks (is.drop n) h
    | .stop (.next _ g m) => return ⟨g,m,ks⟩
    | .stop (.done ..) => throw (.vex .badNext)
  | .inr (.reject e) :: _,_ => .error e
  | .inr (.rsp a) :: is,f => do
    let v ← (f.read a).mapError Calls.Error.vex
    walk l ks is { f with guest := {f.guest with rsp := v} }
  | .inr (.word u a) :: is,f => do
    let addr ← (f.read a).mapError Calls.Error.vex
    let (v,m) ← (Calls.loadWord l f.caller addr).mapError (Calls.Error.vex ∘ Fault.mem)
    let h ← (Frame.write {f with caller := m} u v).mapError Calls.Error.vex
    walk l ks is h
  | .inr (.terminal h a) :: _,f => do
    let pc ← (f.read a).mapError Calls.Error.vex
    target h a.bits pc ks f.guest f.caller
termination_by is _ => is.length

def slot (k : Code) (w : Nat) : Node := ⟨"unique",8*k.length,w⟩
def trap (f : Fault) : List Instruction := (AutoVP.PCode.trap f).map Sum.inl

/-- Descending offsets keep all earlier snapshots available until block exit. -/
def allocate (ts : List Nat) : Code → Temps → List (List Node) → List Instruction
  | .inr (.declareWord i) :: k,t,x =>
    match ts[i]? with
    | none => trap (.undeclaredTemp i)
    | some w =>
      if w != 64 then trap (.typeMismatch w 64)
      else if (t.lookup i).isSome then trap (.redefinedTemp i)
      else allocate ts k t ([constant 64 0]::x)
  | .inr .loadWord :: k,t,[a]::x =>
    .inr (.word (slot k 64) a) :: allocate ts k t ([slot k 64]::x)
  | .inr .rsp :: k,t,[a]::x => .inr (.rsp a) :: allocate ts k t x
  | .inr (.transfer h) :: _,_,[a]::_ =>
    if a.bits == 64 then [.inr (.terminal h a)] else trap .badNext
  | .inr (.reject e) :: _,_,_ => [.inr (.reject e)]
  | .inl (.trap f) :: _,_,_ => trap f
  | .inl (.literal w v) :: k,t,x => allocate ts k t ([constant w v]::x)
  | .inl (.read o w) :: k,t,x =>
    match Guest.read {} o w with
    | .error f => trap f
    | .ok _ => .inl (emit "COPY" (slot k w) [reg o w]) :: allocate ts k t ([slot k w]::x)
  | .inl (.fetch i) :: k,t,x =>
    match t.lookup i with
    | none => trap (.undefinedTemp i)
    | some v => allocate ts k t ([v]::x)
  | .inl .nil :: k,t,x => allocate ts k t ([]::x)
  | .inl .cons :: k,t,vs::[v]::x => allocate ts k t ((v::vs)::x)
  | .inl (.alu n) :: k,t,vs::x =>
    match evalOp n (vs.map fun a => (a.bits,0)) with
    | .error f => trap f
    | .ok (w,_) => (scalar n (slot k w) vs).map Sum.inl ++ allocate ts k t ([slot k w]::x)
  | .inl (.helper n w) :: k,t,vs::x =>
    if n == "amd64g_calculate_condition" && w == 64 && vs.map Node.bits == [64,64,64,64,64] then
      .inl (emit "CALLOTHER" (slot k w) (constant 32 2 :: vs)) :: allocate ts k t ([slot k w]::x)
    else trap (.unsupportedCCall n w vs.length)
  | .inl (.memory e w) :: k,t,x =>
    if e != .le then trap .unsupportedEndian
    else if w != 8 then trap (.badWidth w)
    else allocate ts k t x
  | .inl (.width w) :: k,t,[a]::x =>
    if a.bits == w then allocate ts k t ([a]::x) else trap (.typeMismatch w a.bits)
  | .inl .load :: k,t,[a]::x =>
    .inl (emit "LOAD" (slot k 8) [constant 32 0,a]) :: allocate ts k t ([slot k 8]::x)
  | .inl .select :: k,t,[f]::[v]::[c]::x =>
    if v.bits != f.bits then trap (.typeMismatch v.bits f.bits)
    else
      let u := slot k v.bits
      [emit "COPY" u [v], effect "CBRANCH" [constant 32 2,c], emit "COPY" u [f]].map Sum.inl ++
        allocate ts k t ([u]::x)
  | .inl (.declare i) :: k,t,x =>
    match ts[i]? with
    | none => trap (.undeclaredTemp i)
    | some w =>
      if !validWidth w then trap (.badWidth w)
      else if (t.lookup i).isSome then trap (.redefinedTemp i)
      else allocate ts k t ([constant w 0]::x)
  | .inl (.save i) :: k,t,[v]::[d]::x =>
    if v.bits != d.bits then trap (.typeMismatch d.bits v.bits)
    else allocate ts k ((i,v)::t) x
  | .inl (.write o) :: k,t,[v]::x =>
    match Guest.write {} o v.bits 0 with
    | .error f => trap f
    | .ok _ => .inl (emit "COPY" (reg o v.bits) [v]) :: allocate ts k t x
  | .inl (.rip pc) :: k,t,x => .inl (emit "COPY" (reg offRIP 64) [constant 64 pc]) :: allocate ts k t x
  | .inl .store :: k,t,[v]::[a]::x =>
    if v.bits == 8 || v.bits == 64 then
      .inl (effect "STORE" [constant 32 0,a,v]) :: allocate ts k t x
    else trap (.badWidth v.bits)
  | .inl (.cbranch pc) :: k,t,[v]::x => .inl (effect "CBRANCH" [dest pc,v]) :: allocate ts k t x
  | _,_,_ => trap .badNext

structure Block where
  address : Nat
  ops : List Instruction

def compile (b : Calls.Block) : Block :=
  ⟨b.raw.address, if b.raw.ipOffset == offRIP then allocate b.raw.types (code b) [] []
    else [.inr (.reject .metadata)]⟩

def toPCode (bs : List Calls.Block) : List Block := bs.map compile

def step (l : Codec.Layout) (b : Block) (s : Calls.Machine) : Except Calls.Error Calls.Machine := do
  unless l.valid && b.address == s.guest.rip && b.address < bitMod 64 do throw .metadata
  walk l s.expected b.ops ⟨s.guest,s.memory,[]⟩

def execute (l : Codec.Layout) (bs : List Block) :=
  Calls.run fun pc s => (Calls.lookup Block.address bs pc).bind fun b => step l b s

/-- Rows accepted by AutoVP's Ghidra adapter, with aligned diagnostic and monitor tables. -/
def exportBlock (b : Block) : (String × List (Option Fault)) × List (Option Special) :=
  (AutoVP.PCode.wire (b.ops.map raw), b.ops.map fun i => i.elim (fun _ => none) some)

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls
