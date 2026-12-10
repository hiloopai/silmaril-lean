module

public import Silmaril.Logic.Lem.Library.Word.Defs

/-! # Operations common to both word libraries and target-sensitive field operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

variable {w v : Nat}

/-- HOL4 uses FCP indexing in bit_field_insert, without the bounds check of
word_bit. Out-of-bounds finite_index selects a coordinate of the supplied
word. Keep the choice uniform in the word. It never affects a fitting field. -/
structure HolIndex where
  outside : (n : Nat) → Nat → Fin (n + 1)

def HolIndex.read (c : HolIndex) (x : BitVec w) (i : Nat) : Bool :=
  if i < w then x.getLsbD i else x.getLsbD (c.outside (w-1) i).val

inductive Backend where
  | hol (indices : HolIndex)
  | isabelle

def Backend.target : Backend → Surface.Target
  | .hol _ => .hol
  | .isabelle => .isabelle

/-- Machine_word.bitlistFromWord, most significant bit first. -/
def toBl (x : BitVec w) : List Bool :=
  (List.ofFn fun i : Fin w => x.getLsbD i).reverse

def ofBl (w : Nat) (bs : List Bool) : BitVec w :=
  (BitVec.ofBoolListLE bs.reverse).setWidth w

def tabulate (w : Nat) (f : Nat → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin w => f i)).setWidth w

def setBit (x : BitVec w) (i : Nat) (b : Bool) : BitVec w :=
  tabulate w fun j => if i = j then b else x.getLsbD j

def concat (n : Nat) (x : BitVec w) (y : BitVec v) : BitVec n :=
  (x ++ y).setWidth n

/-- The source order is lo, hi, word. HOL4 reverses the endpoints.
Isabelle drops hi entirely. -/
def Backend.extract (b : Backend) (n lo hi : Nat) (x : BitVec w) : BitVec n :=
  match b with
  | .hol _ => (x.extractLsb' lo (hi+1-lo)).setWidth n
  | .isabelle => x.extractLsb' lo n

/-- Literal take/append/drop from the pinned Isabelle Lem.word_update. -/
def Backend.update (b : Backend) (x : BitVec w) (lo hi : Nat) (y : BitVec v) : BitVec w :=
  match b with
  | .hol c => tabulate w fun i =>
      if lo ≤ i ∧ i ≤ hi then c.read y (i - lo) else x.getLsbD i
  | .isabelle => ofBl w ((toBl x).take (w-hi-1) ++ toBl y ++ (toBl x).drop (w-lo))

/-- Arithmetic uses signed and
unsigned readings. Division by zero uses the prover definitions. -/
inductive Arithmetic where
  | plus | minus | times | unsignedDivide | signedDivide | modulo
  deriving DecidableEq, Repr

def Arithmetic.run (op : Arithmetic) (x y : BitVec w) : BitVec w :=
  match op with
  | .plus => x + y
  | .minus => x - y
  | .times => x * y
  | .unsignedDivide => x / y
  | .signedDivide => x.sdiv y
  | .modulo => x % y

/-- Equations over unbounded integers and naturals, with a final modular conversion. -/
def Arithmetic.spec (op : Arithmetic) (x y : BitVec w) : BitVec w :=
  match op with
  | .plus => .ofNat w (x.toNat + y.toNat)
  | .minus => .ofNat w (2^w - y.toNat + x.toNat)
  | .times => .ofNat w (x.toNat * y.toNat)
  | .unsignedDivide => .ofNat w (x.toNat / y.toNat)
  | .signedDivide => .ofInt w (x.toInt.tdiv y.toInt)
  | .modulo => .ofNat w (x.toNat % y.toNat)

/-- HOL4 word_quot is defined by sign tests and unsigned division. -/
def holQuot (x y : BitVec w) : BitVec w :=
  if x.msb then
    if y.msb then (-x) / (-y) else -((-x) / y)
  else if y.msb then -(x / (-y)) else x / y

inductive Compare where
  | signedLess | signedLessEq | unsignedLess | unsignedLessEq
  deriving DecidableEq, Repr

def Compare.run (op : Compare) (x y : BitVec w) : Bool :=
  match op with
  | .signedLess => x.slt y
  | .signedLessEq => x.sle y
  | .unsignedLess => x.ult y
  | .unsignedLessEq => x.ule y

inductive LogicOp where
  | land | lor | lxor
  deriving DecidableEq, Repr

def LogicOp.run (op : LogicOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .land => x &&& y
  | .lor => x ||| y
  | .lxor => x ^^^ y

inductive Shift where
  | left | right | arithmetic
  deriving DecidableEq, Repr

def Shift.run (op : Shift) (x : BitVec w) (n : Nat) : BitVec w :=
  match op with
  | .left => x <<< n
  | .right => x >>> n
  | .arithmetic => x.sshiftRight n

end Silmaril.Logic.Lem.Library.Word
