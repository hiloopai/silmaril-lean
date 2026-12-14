module

public import Silmaril.Calculi.Forth.Variants.Defs

/-!
# Compiling concrete Forth to the fixed Wasm interpreter's program argument

The compiler operates on the ordinary reader's resolved dictionary addresses.
It computes a packed argument and a sufficient source-machine budget without
running either interpreter on a sample input.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthSource

open Silmaril.Calculi.Forth

abbrev Cell := BitVec 32
abbrev Source := Variants.Program Cell Concrete.Prim
abbrev Body := Code Cell Nat Concrete.Prim

/-- All instructions representable by the front end. Padding and the unknown
opcode have no source instruction. -/
inductive Op where
  | dup | drop | swap | add | sub | mul
  | lit (value : Fin 8)
  deriving Repr, DecidableEq

def Op.digit : Op → Nat
  | .dup => 1
  | .drop => 2
  | .swap => 3
  | .add => 4
  | .sub => 5
  | .mul => 6
  | .lit n => 8 + n.val

/-- Least significant digit first. The compiler checks the length before
converting this natural number to 32 bits. -/
def digits : List Op → Nat
  | [] => 0
  | op :: rest => op.digit + 16 * digits rest

def pack (ops : List Op) : Cell := BitVec.ofNat 32 (digits ops)

structure Program where
  ops : List Op
  /-- Source dispatches, calls, returns and the final halt. -/
  fuel : Nat
  deriving Repr, DecidableEq

def Program.code (p : Program) : Cell := pack p.ops

inductive Error where
  | parse (error : Concrete.ParseError)
  | primitive (op : Concrete.Prim)
  | branch
  | literal (value : Int)
  | missing (address : Nat)
  | expansionLimit
  | tooLong (count : Nat)
  | underflow (op : Op)
  | capacity
  | resultDepth (depth : Nat)
  deriving Repr, DecidableEq

def primitive : Concrete.Prim → Except Error Op
  | .stack .dup => .ok .dup
  | .stack .drop => .ok .drop
  | .stack .swap => .ok .swap
  | .add => .ok .add
  | .sub => .ok .sub
  | .mul => .ok .mul
  | p => .error (.primitive p)

/-- Screen every body before signed translation. In particular an integer
congruent to a small literal is insufficient. -/
def screen (ws : Concrete.Body) : Except Error Unit := do
  for w in ws do
    match w with
    | .lit n => unless 0 ≤ n && n < 8 do throw (.literal n)
    | .prim p => discard (primitive p)
    | .branch .. => throw .branch
    | .call _ => pure ()

def classify : Word Cell Nat Concrete.Prim → Except Error (Op ⊕ Nat)
  | .lit v => if h : v.toNat < 8 then .ok (.inl (.lit ⟨v.toNat, h⟩)) else .error (.literal v.toInt)
  | .prim p => (primitive p).map Sum.inl
  | .call a => .ok (.inr a)
  | .branch .. => .error .branch

def Program.advance (p : Program) : Program := ⟨p.ops, p.fuel + 1⟩

def Program.emit (op : Op) (p : Program) : Program := ⟨op :: p.ops, p.fuel + 1⟩

/-- Each recursive call spends one unit of the same budget. A dictionary
call saves its continuation. Returning consumes another unit even for an
empty definition. -/
def expand (src : Source) : Nat → Body → List Body → Except Error Program
  | 0, _, _ => .error .expansionLimit
  | _ + 1, [], [] => .ok ⟨[], 1⟩
  | n + 1, [], k :: ks => (expand src n k ks).map Program.advance
  | n + 1, w :: ws, ks =>
    match classify w with
    | .error e => .error e
    | .ok (.inl op) => (expand src n ws ks).map (Program.emit op)
    | .ok (.inr a) =>
      match src.dict a with
      | none => .error (.missing a)
      | some body => (expand src n body (ws :: ks)).map Program.advance

/-- Exact depth after a source instruction, or underflow. -/
def Op.next : Op → Nat → Option Nat
  | .lit _, d => some (d + 1)
  | .dup, d + 1 => some (d + 2)
  | .drop, d + 1 => some d
  | .swap, d + 2 => some (d + 2)
  | .add, d + 2 | .sub, d + 2 | .mul, d + 2 => some (d + 1)
  | _, _ => none

/-- Check every intermediate depth, including the final depth. -/
def check (ops : List Op) (depth : Nat) : Except Error Unit :=
  if depth > 2 then .error .capacity else
  match ops with
  | [] => if depth = 1 then .ok () else .error (.resultDepth depth)
  | op :: rest =>
    match op.next depth with
    | none => .error (.underflow op)
    | some d => check rest d

/-- Bound total expansion work, including repeated calls emitting no opcodes. -/
def budget : Nat := 64

def screenProgram (p : Concrete.Program) : Except Error Unit := do
  screen p.main
  for (_, ws) in p.entries do screen ws

def compileProgram (p : Concrete.Program) : Except Error Program := do
  screenProgram p
  let src := Variants.Signed.compile 32 p
  let result ← expand src budget src.main []
  if result.ops.length > 8 then .error (.tooLong result.ops.length)
  else (check result.ops 1).map (fun _ => result)

/-- Produce the first argument of `eval(code, input)` from concrete text.
The input cell is supplied only when invoking the fixed interpreter. -/
def compile (text : String) : Except Error Program :=
  match Concrete.parse text with
  | .error e => .error (.parse e)
  | .ok p => compileProgram p

end Silmaril.Wasm.Execution.ForthSource
