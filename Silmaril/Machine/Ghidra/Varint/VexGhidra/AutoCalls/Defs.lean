module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Defs

/-! Compilation to the linear allocation IR, extending AutoVP with call-profile effects. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls

open Vex Calls

inductive Extra where
  | declareWord (id : Nat)
  | loadWord
  | rsp
  | transfer (hint : Hint)
  | reject (error : Error)

abbrev Code := List (Sum AutoVP.Inst Extra)

def lift (chunk : AutoVP.Code) (k : Code) : Code := chunk.map Sum.inl ++ k

def expression (e : Raw.Expr) (k : Code) := lift (AutoVP.expr e []) k

def statement (s : Raw.Stmt) (k : Code) : Code :=
  match s with
  | .wrTmp i (.load .le 64 addr) =>
    .inr (.declareWord i) :: expression addr
      (.inl (.width 64) :: .inr .loadWord :: .inl (.save i) :: k)
  | .abiHint .. => k
  | .put r e =>
    if r == offRSP then expression e (.inl (.width 64) :: .inr .rsp :: k)
    else lift (AutoVP.body [s] []) k
  | _ => lift (AutoVP.body [s] []) k

def terminal (b : Block) : Code :=
  match hint b.raw.jumpKind b.continuation with
  | .error e => [.inr (.reject e)]
  | .ok h => expression b.raw.next [.inr (.transfer h)]

def code (b : Block) : Code := b.raw.statements.foldr statement (terminal b)

/-- Validate a computed target before applying the continuation monitor. -/
def target (h : Hint) (w pc : Nat) (ks : List Nat) (g : Guest) (m : Codec.State) :
    Except Error Machine := do
  unless w == 64 && pc < bitMod 64 do throw (.vex .badNext)
  commit h pc ks g m

/-- Allocation IR semantics. The monitor is consulted only at terminal transfers. -/
def run (l : Codec.Layout) (ts ks : List Nat) :
    Code → Guest → TempEnv → Codec.State → AutoVP.Stack → Except Error Machine
  | .inr (.reject e) :: _,_,_,_,_ => .error e
  | .inr (.transfer h) :: _,g,_,s,[(w,pc)] :: _ => target h w pc ks g s
  | .inr .rsp :: k,g,t,s,[(_,v)] :: x => run l ts ks k {g with rsp := v} t s x
  | .inr (.declareWord i) :: k,g,t,s,x => do
    let some w := ts[i]? | throw (.vex (.undeclaredTemp i))
    unless w == 64 do throw (.vex (.typeMismatch w 64))
    if (t.find? (·.1 == i)).isSome then throw (.vex (.redefinedTemp i))
    run l ts ks k g t s ([(64,0)] :: x)
  | .inr .loadWord :: k,g,t,s,[(_,a)] :: x => do
    let (v,u) ← (Calls.loadWord l s a).mapError (Error.vex ∘ Fault.mem)
    run l ts ks k g t u ([(64,v)] :: x)
  | .inl (.trap f) :: _, _, _, _, _ => .error (.vex f)
  | .inl (.literal w v) :: k, g,t,s,x => run l ts ks k g t s ([(w,v)] :: x)
  | .inl (.read o w) :: k,g,t,s,x => do
    let v ← (g.read o w).mapError Error.vex
    run l ts ks k g t s ([(w,v)] :: x)
  | .inl (.fetch i) :: k,g,t,s,x => do
    let v ← (lookupTemp t i).mapError Error.vex
    run l ts ks k g t s ([v] :: x)
  | .inl .nil :: k,g,t,s,x => run l ts ks k g t s ([] :: x)
  | .inl .cons :: k,g,t,s,vs :: [v] :: x => run l ts ks k g t s ((v :: vs) :: x)
  | .inl (.alu n) :: k,g,t,s,vs :: x => do
    let v ← (evalOp n vs).mapError Error.vex
    run l ts ks k g t s ([v] :: x)
  | .inl (.helper n w) :: k,g,t,s,vs :: x => do
    let v ← (evalCCall n w vs).mapError Error.vex
    run l ts ks k g t s ([v] :: x)
  | .inl (.memory e w) :: k,g,t,s,x => do
    unless e == .le do throw (.vex .unsupportedEndian)
    unless w == 8 do throw (.vex (.badWidth w))
    run l ts ks k g t s x
  | .inl (.width w) :: k,g,t,s,[(a,v)] :: x => do
    unless a == w do throw (.vex (.typeMismatch w a))
    run l ts ks k g t s ([(a,v)] :: x)
  | .inl .load :: k,g,t,s,[(_,a)] :: x =>
    match Codec.load l s a with
    | .ok (v,u) => run l ts ks k g t u ([(8,v)] :: x)
    | .error f => .error (.vex (.mem f))
  | .inl .select :: k,g,t,s,[(fw,f)] :: [(tw,v)] :: [(cw,c)] :: x => do
    unless tw == fw do throw (.vex (.typeMismatch tw fw))
    run l ts ks k g t s ([(tw,if (if cw == 1 then c == 1 else c != 0) then v else f)] :: x)
  | .inl (.declare i) :: k,g,t,s,x => do
    let some w := ts[i]? | throw (.vex (.undeclaredTemp i))
    unless validWidth w do throw (.vex (.badWidth w))
    if (t.find? (·.1 == i)).isSome then throw (.vex (.redefinedTemp i))
    run l ts ks k g t s ([(w,0)] :: x)
  | .inl (.save i) :: k,g,t,s,[(w,v)] :: [(d,_)] :: x => do
    unless w == d do throw (.vex (.typeMismatch d w))
    run l ts ks k g ((i,w,v)::t) s x
  | .inl (.write o) :: k,g,t,s,[(w,v)] :: x => do
    let h ← (g.write o w v).mapError Error.vex
    run l ts ks k h t s x
  | .inl (.rip pc) :: k,g,t,s,x => run l ts ks k {g with rip := pc} t s x
  | .inl .store :: k,g,t,s,[(w,v)] :: [(_,a)] :: x => do
    unless w == 8 || w == 64 do throw (.vex (.badWidth w))
    match Codec.store l s a (w / 8) v with
    | .ok u => run l ts ks k g t u x
    | .error f => .error (.vex (.mem f))
  | .inl (.cbranch pc) :: k,g,t,s,[(cw,v)] :: x =>
    if (if cw == 1 then v == 1 else v != 0) then .ok ⟨{g with rip := pc},s,ks⟩ else run l ts ks k g t s x
  | _,_,_,_,_ => .error (.vex .badNext)

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls
