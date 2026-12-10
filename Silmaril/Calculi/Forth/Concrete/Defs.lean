module

public import Silmaril.Calculi.Forth.Defs

/-! # A batch compiler for an integer Forth dialect -/

@[expose] public section

namespace Silmaril.Calculi.Forth

namespace Concrete

inductive Prim where
  | stack (op : StackOp)
  | add | sub | mul | div | eq | lt | zeroEq
  deriving Repr, DecidableEq

def flag (p : Bool) : Int := if p then -1 else 0

/-- Unbounded integers. Division truncates toward zero. -/
def Prim.apply : Prim → List Int → Outcome Int
  | .stack op, s => op.apply s
  | .add, b :: a :: s => .ok ((a + b) :: s)
  | .sub, b :: a :: s => .ok ((a - b) :: s)
  | .mul, b :: a :: s => .ok ((a * b) :: s)
  | .div, b :: a :: s => if b == 0 then .error .invalidOperand else .ok (a.tdiv b :: s)
  | .eq, b :: a :: s => .ok (flag (a == b) :: s)
  | .lt, b :: a :: s => .ok (flag (decide (a < b)) :: s)
  | .zeroEq, a :: s => .ok (flag (a == 0) :: s)
  | _, _ => .error .underflow

def primitive? : String → Option Prim
  | "dup" => some (.stack .dup)
  | "drop" => some (.stack .drop)
  | "swap" => some (.stack .swap)
  | "over" => some (.stack .over)
  | "rot" => some (.stack .rot)
  | "nip" => some (.stack .nip)
  | "tuck" => some (.stack .tuck)
  | "2dup" => some (.stack .twoDup)
  | "2drop" => some (.stack .twoDrop)
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | "=" => some .eq
  | "<" => some .lt
  | "0=" => some .zeroEq
  | _ => none

abbrev Body := Code Int Nat Prim

/-- Calls hold addresses. Private branch blocks and public definitions share the address space. -/
structure Program where
  entries : List (Nat × Body)
  main : Body
  deriving Repr, DecidableEq

def Program.machine (p : Program) : Machine Int Nat Prim :=
  ⟨fun n => lookup n p.entries, Prim.apply, (· != 0)⟩

def Program.run (p : Program) (fuel : Nat) (input : List Int := []) : Option (Outcome Int) :=
  p.machine.run fuel ⟨p.main, input, []⟩

inductive ParseError where
  | missingName
  | invalidName (name : String)
  | unknown (name : String)
  | unexpected (token : String)
  | missingEnd (token : String)
  deriving Repr, DecidableEq

/-- Saved prefix and optional, already completed true block for an open IF. -/
structure Frame where
  beforeRev : Body
  yes : Option Body

structure Definition where
  name : String
  address : Nat
  mainRev : Body

structure Compiler where
  next : Nat := 0
  names : List (String × Nat) := []
  entries : List (Nat × Body) := []
  current : Option Definition := none
  frames : List Frame := []
  codeRev : Body := []

def Compiler.emit (c : Compiler) (w : Word Int Nat Prim) : Compiler :=
  { c with codeRev := w :: c.codeRev }

/-- Most recent completed user definition, then primitive, then integer literal. -/
def Compiler.resolve (c : Compiler) (t : String) : Except ParseError (Word Int Nat Prim) :=
  match lookup t c.names with
  | some n => .ok (.call n)
  | none =>
    match primitive? t with
    | some op => .ok (.prim op)
    | none =>
      match t.toInt? with
      | some a => .ok (.lit a)
      | none => .error (.unknown t)

def Compiler.token (c : Compiler) (t : String) : Except ParseError Compiler := do
  match t with
  | ";" =>
    let some d := c.current | throw (.unexpected t)
    unless c.frames.isEmpty do throw (.missingEnd "then")
    return { c with current := none, codeRev := d.mainRev,
                    names := (d.name, d.address) :: c.names,
                    entries := (d.address, c.codeRev.reverse) :: c.entries }
  | "recurse" =>
    let some d := c.current | throw (.unexpected t)
    return c.emit (.call d.address)
  | "if" =>
    unless c.current.isSome do throw (.unexpected t)
    return { c with frames := ⟨c.codeRev, none⟩ :: c.frames, codeRev := [] }
  | "else" =>
    let ⟨before, none⟩ :: rest := c.frames | throw (.unexpected t)
    return { c with frames := ⟨before, some c.codeRev.reverse⟩ :: rest, codeRev := [] }
  | "then" =>
    let f :: rest := c.frames | throw (.unexpected t)
    let (yes, no) := match f.yes with
      | none => (c.codeRev.reverse, [])
      | some yes => (yes, c.codeRev.reverse)
    return { c with next := c.next + 2, frames := rest,
                    entries := (c.next, yes) :: (c.next + 1, no) :: c.entries,
                    codeRev := .branch c.next (c.next + 1) :: f.beforeRev }
  | _ => return c.emit (← c.resolve t)

/-- Reserve an address at the colon. Publish the name only at the semicolon.
Ordinary uses in a redefinition can thus refer to the previous definition. -/
def Compiler.compile (c : Compiler) : List String → Except ParseError Program
  | [] =>
    if !c.frames.isEmpty then .error (.missingEnd "then")
    else if c.current.isSome then .error (.missingEnd ";")
    else .ok ⟨c.entries, c.codeRev.reverse⟩
  | [":"] => .error .missingName
  | ":" :: name :: ts =>
    if c.current.isSome then .error (.unexpected ":")
    else if [":", ";", "if", "else", "then", "recurse"].contains name || name.toInt?.isSome then
      .error (.invalidName name)
    else
      let d : Definition := ⟨name, c.next, c.codeRev⟩
      Compiler.compile { c with current := some d, next := c.next + 1, codeRev := [] } ts
  | t :: ts => do
    let c' ← c.token t
    c'.compile ts

/-- Whitespace separates all tokens, including delimiters. Names are folded to lowercase. -/
def parse (source : String) : Except ParseError Program :=
  let tokens := (source.toLower.splitToList Char.isWhitespace).filter (· != "")
  Compiler.compile {} tokens

/-- Batch compilation precedes execution. Exhaustion does not signal a language fault. -/
inductive Result where
  | parseError (error : ParseError)
  | timeout
  | fault (error : Fault)
  | ok (stack : List Int)
  deriving Repr, DecidableEq

def interpret (source : String) (fuel : Nat) (input : List Int := []) : Result :=
  match parse source with
  | .error e => .parseError e
  | .ok p =>
    match p.run fuel input with
    | none => .timeout
    | some (.error e) => .fault e
    | some (.ok s) => .ok s

end Concrete
end Silmaril.Calculi.Forth
