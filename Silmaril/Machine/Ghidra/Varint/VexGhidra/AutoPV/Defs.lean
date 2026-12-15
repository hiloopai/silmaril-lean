module

public import Silmaril.Machine.Ghidra.Varint.Codec.Run

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec

/-- Expressions in the exact profile. Temporary zero is the most recent binding. -/
inductive Expr where
  | get (cell : Varnode)
  | tmp (index : Nat)
  | un (op : Unary) (outBytes inBytes : Nat) (x : Expr)
  | bin (op : Binary) (bytes : Nat) (x y : Expr)
  deriving Repr, DecidableEq

def eval (s : Scratch) (env : List Nat) : Expr → Except Fault Nat
  | .get cell => s.read cell
  | .tmp i => match env[i]? with
    | some x => .ok x
    | none => .error .undefinedTemp
  | .un op d a x => do return op.eval d a (← eval s env x)
  | .bin op a x y => do return op.eval a (← eval s env x) (← eval s env y)

/-- Straight-line IRSB with explicit terminal transfer. Loads bind a fresh temporary. -/
inductive Body where
  | check (ok : Bool) (rest : Body)
  | wrTmp (width : Nat) (value : Expr) (rest : Body)
  | load8 (address : Expr) (rest : Body)
  | put (cell : Varnode) (value : Expr) (rest : Body)
  | storeLE (address : Expr) (bytes : Nat) (value : Expr) (rest : Body)
  | exit (guard : Expr) (taken : Nat) (rest : Body)
  | jump (pc : Nat)
  | fall
  | ret
  | trap (dead : Body)
  deriving Repr, DecidableEq

def run (l : Layout) (ft : Nat) : Body → Scratch → List Nat → State → Except Fault Flow
  | .check ok k, s, e, m => do
    unless ok do throw .badWidth
    run l ft k s e m
  | .wrTmp _ x k, s, e, m => do run l ft k s ((← eval s e x) :: e) m
  | .load8 a k, s, e, m => do
    let (v, m) ← load l m (← eval s e a)
    run l ft k s (v :: e) m
  | .put d x k, s, e, m => do run l ft k (← s.write d (← eval s e x)) e m
  | .storeLE a n x k, s, e, m => do
    let m ← store l m (← eval s e a) n (← eval s e x)
    run l ft k s e m
  | .exit x t k, s, e, m => do
    if (← eval s e x) = 0 then run l ft k s e m else return .next t s.regs m
  | .jump t, s, _, m => .ok (.next t s.regs m)
  | .fall, s, _, m => .ok (.next ft s.regs m)
  | .ret, s, _, m => .ok (.done s.regs m)
  | .trap _, _, _, _ => .error .unsupported

def lower : List Op → Body
  | [] => .fall
  | .unary op d a :: xs =>
    .check (op.widths d.size a.size)
      (.wrTmp d.size (.un op d.size a.size (.get a)) (.put d (.tmp 0) (lower xs)))
  | .binary op d a b :: xs =>
    .check (op.widths d.size a.size b.size)
      (.wrTmp d.size (.bin op a.size (.get a) (.get b)) (.put d (.tmp 0) (lower xs)))
  | .LOAD_RAM d a :: xs =>
    .check (d.size == 1 && a.size == 8) (.load8 (.get a) (.put d (.tmp 0) (lower xs)))
  | .STORE_RAM a x :: xs => .check (a.size == 8) (.storeLE (.get a) x.size (.get x) (lower xs))
  | [.CBRANCH t c] => .check (c.size == 1) (.exit (.get c) t .fall)
  | [.BRANCH t] => .jump t
  | .CBRANCH t c :: xs => .trap (.exit (.get c) t (lower xs))
  | .BRANCH t :: xs => .trap (.check true (.exit (.get (.k 1 1)) t (lower xs)))
  | .RETURN x :: xs => .trap (.wrTmp x.size (.get x) (lower xs))

structure Block where
  address : Nat
  length : Nat
  body : Body
  deriving Repr, DecidableEq

def linkage : List Op :=
  [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP]

def compile (i : Instr) : Block :=
  ⟨i.pc, i.size, if i.ops = linkage then .ret else lower i.ops⟩

def step (b : Block) (l : Layout) (r : Regs) (m : State) : Except Fault Flow :=
  run l (b.address + b.length) b.body ⟨r, []⟩ [] m

def execute (code : List Block) (l : Layout) :
    Nat → Nat → Regs → State → Except Fault (Regs × State)
  | 0, _, _, _ => .error .exhausted
  | n + 1, pc, r, m => do
    let some b := code.find? (·.address == pc) | throw .badPC
    match ← step b l r m with
    | .done r m => return (r, m)
    | .next t r m => execute code l n t r m

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
