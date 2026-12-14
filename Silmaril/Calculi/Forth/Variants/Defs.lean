module

public import Silmaril.Calculi.Forth.Concrete.Defs

/-! # Data-driven Forth programs and fixed-width signed cells -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

variable {A B P Q : Type}

/-- A finite, possibly recursive dictionary and entry point. A program carries
only data. The interpreter supplies the meanings of primitives and flags. -/
structure Program (A P : Type) where
  entries : List (Nat × Code A Nat P)
  main : Code A Nat P
  deriving Repr, DecidableEq

namespace Program

def ofConcrete (p : Concrete.Program) : Program Int Concrete.Prim := ⟨p.entries, p.main⟩

def dict (p : Program A P) (n : Nat) := lookup n p.entries

def start (p : Program A P) (s : List A := []) : State A Nat P := ⟨p.main, s, []⟩

def translate (a : A → B) (op : P → Q) : Word A Nat P → Word B Nat Q
  | .lit x => .lit (a x)
  | .prim p => .prim (op p)
  | .call n => .call n
  | .branch y n => .branch y n

/-- Addresses, including private branch blocks, are stable under translation. -/
def map (p : Program A P) (a : A → B) (op : P → Q) : Program B Q :=
  let code := List.map (translate a op)
  ⟨p.entries.map fun (n, ws) => (n, code ws), code p.main⟩

end Program

namespace Signed

open Concrete (Prim)

def compile (w : Nat) (p : Concrete.Program) : Program (BitVec w) Prim :=
  (Program.ofConcrete p).map (BitVec.ofInt w) id

/-- Fixed-width arithmetic, signed order and truncation towards zero.
Division by zero faults. The quotient of MIN by -1 wraps to MIN. -/
def apply {w : Nat} : Prim → List (BitVec w) → Outcome (BitVec w)
  | .stack op, s => op.apply s
  | .add, b :: a :: s => .ok ((a + b) :: s)
  | .sub, b :: a :: s => .ok ((a - b) :: s)
  | .mul, b :: a :: s => .ok ((a * b) :: s)
  | .div, b :: a :: s =>
    if b.toInt == 0 then .error .invalidOperand
    else .ok (BitVec.ofInt w (a.toInt.tdiv b.toInt) :: s)
  | .eq, b :: a :: s => .ok (BitVec.ofInt w (Concrete.flag (a.toInt == b.toInt)) :: s)
  | .lt, b :: a :: s => .ok (BitVec.ofInt w (Concrete.flag (decide (a.toInt < b.toInt))) :: s)
  | .zeroEq, a :: s => .ok (BitVec.ofInt w (Concrete.flag (a.toInt == 0)) :: s)
  | _, _ => .error .underflow

def machine {w : Nat} (p : Program (BitVec w) Prim) : Machine (BitVec w) Nat Prim :=
  ⟨p.dict, apply, fun a => a.toInt != 0⟩

def run (w : Nat) (p : Concrete.Program) (fuel : Nat) (s : List Int := []) :
    Option (Outcome (BitVec w)) :=
  let q := compile w p
  (machine q).run fuel (q.start (s.map (BitVec.ofInt w)))

/-- Parse with the ordinary batch compiler. Display signed representatives. -/
def interpret (w : Nat) (src : String) (fuel : Nat) (s : List Int := []) : Concrete.Result :=
  match Concrete.parse src with
  | .error e => .parseError e
  | .ok p =>
    match run w p fuel s with
    | none => .timeout
    | some (.error e) => .fault e
    | some (.ok t) => .ok (t.map BitVec.toInt)

/-- Signed residue modulo 2^w. Width zero gives the single cell 0. -/
def wrap (w : Nat) (x : Int) := x.bmod (2^w)

/-- Only non-ring operations need to observe the signed representatives. -/
def operands (w : Nat) : Prim → List Int → List Int
  | .div, b :: a :: s | .eq, b :: a :: s | .lt, b :: a :: s => wrap w b :: wrap w a :: s
  | .zeroEq, a :: s => wrap w a :: s
  | _, s => s

/-- Independent integer specification. Ring operations can use unbounded
intermediates. Reducing only at observations gives the same terminal bits. -/
def modular (w : Nat) (p : Concrete.Program) : Machine Int Nat Prim :=
  ⟨p.machine.dict, fun op s => op.apply (operands w op s), fun a => wrap w a != 0⟩

/-- Sufficient local condition for agreement with ordinary integer Forth. -/
def safeAt (w : Nat) (c : State Int Nat Prim) : Bool :=
  match c.code, c.stack with
  | .prim op :: _, s => operands w op s == s
  | .branch _ _ :: _, a :: _ => (wrap w a != 0) == (a != 0)
  | _, _ => true

/-- Check only the path taken by the ordinary integer machine. No range
restriction on unused dictionary bodies or intermediate ring results. -/
def safe (w : Nat) (p : Concrete.Program) : Nat → State Int Nat Prim → Bool
  | 0, _ => true
  | n + 1, c => safeAt w c && match p.machine.step c with
    | .halt _ => true
    | .more d => safe w p n d

end Signed
end Silmaril.Calculi.Forth.Variants
