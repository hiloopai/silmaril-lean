module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

/-! Explicit transfers over IRSBs. The continuation list is a validator,
never a source of architectural values. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls

open Vex

structure Machine where
  guest : Guest
  memory : Codec.State
  expected : List Nat
  deriving DecidableEq, Repr

inductive Error where
  | vex (fault : Fault)
  | metadata | emptyReturn | missingPC (pc : Nat) | duplicatePC (pc : Nat)
  | mismatch (expected actual : Nat)
  deriving DecidableEq, Repr

structure Block where
  raw : Raw.Block
  continuation : Option Nat := none

abbrev Frame := Guest × TempEnv × Codec.State

/-- Only this interpreter enables explicit full-width RSP writes.
ABI hints are inert annotations. Conditional exits are outside this profile. -/
def effect (l : Codec.Layout) (types : List Nat) (f : Frame) (s : Raw.Stmt) :
    Except Fault Frame := do
  let (g, env, mem) := f
  match s with
  | .abiHint .. => return f
  | .exit .. => throw .nonFinalExit
  | .put offset e =>
    if offset == offRSP then
      let (w, v, m) ← evalExpr .withMemory l g env mem e
      unless w == 64 do throw (.typeMismatch 64 w)
      return ({ g with rsp := v }, env, m)
  | _ => pure ()
  let .inl out ← execStmts .withMemory l types [s] g env mem | throw .badNext
  return out

inductive Hint where
  | jump | call (resume : Nat) | ret

def transfer (l : Codec.Layout) (h : Hint) (target : Raw.Expr)
    (stack : List Nat) (f : Frame) : Except Error Machine := do
  let (g, env, mem) := f
  let (w, pc, m) ← (evalExpr .withMemory l g env mem target).mapError Error.vex
  unless w == 64 && pc < bitMod 64 do throw (.vex .badNext)
  let out : Machine := ⟨{ g with rip := pc }, m, stack⟩
  match h with
  | .jump => return out
  | .call resume =>
    unless resume < bitMod 64 do throw .metadata
    return { out with expected := resume :: stack }
  | .ret =>
    let want :: rest := stack | throw .emptyReturn
    unless want == pc do throw (.mismatch want pc)
    return { out with expected := rest }

def hint (kind : String) (resume : Option Nat) : Except Error Hint :=
  match kind, resume with
  | "Ijk_Boring", none => .ok .jump
  | "Ijk_Call", some k => .ok (.call k)
  | "Ijk_Ret", none => .ok .ret
  | _, _ => .error .metadata

def step (l : Codec.Layout) (b : Block) (s : Machine) : Except Error Machine := do
  unless l.valid && b.raw.ipOffset == offRIP && b.raw.address == s.guest.rip &&
    b.raw.address < bitMod 64 do throw .metadata
  let h ← hint b.raw.jumpKind b.continuation
  let f ← (b.raw.statements.foldlM (effect l b.raw.types)
    (s.guest, [], s.memory)).mapError Error.vex
  transfer l h b.raw.next s.expected f

/-- Start with an external return address in expected. An empty list is terminal. -/
def run (fetch : Nat → Machine → Except Error Machine) :
    Nat → Machine → Except Error Machine
  | fuel, s =>
    if s.expected.isEmpty then .ok s else
    match fuel with
    | 0 => .error (.vex .exhausted)
    | n+1 => (fetch s.guest.rip s).bind (run fetch n)

def lookup {α : Type} (address : α → Nat) (blocks : List α) (pc : Nat) : Except Error α :=
  match blocks.filter (fun b => address b == pc) with
  | [] => .error (.missingPC pc)
  | [b] => .ok b
  | _ => .error (.duplicatePC pc)

def execute (l : Codec.Layout) (blocks : List Block) :=
  run fun pc s => (lookup (·.raw.address) blocks pc).bind fun b => step l b s

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
