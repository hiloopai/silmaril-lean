module

public import Silmaril.Logic.Lem.Library.Word.Operations

/-! # Representation and conversion equations from Lem's Word library

The length and explicit sign are independent fields. These functions give a
reference semantics for the source definitions, not external replacements.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

structure BitSeq where
  len : Option Nat
  sign : Bool
  low : List Bool
  deriving DecidableEq, Repr

namespace BitSeq

def boolList (n : Nat) (x : BitSeq) : List Bool :=
  x.low.take n ++ List.replicate (n-x.low.length) x.sign

def fromBoolList (bs : List Bool) : Option BitSeq :=
  bs.getLast?.map fun s => ⟨some bs.length, s, bs.dropLast⟩

def trim (s : Bool) (bs : List Bool) := (bs.reverse.dropWhile (· == s)).reverse

def prefixBits (x : BitSeq) : List Bool :=
  match x.len with
  | none => x.low
  | some n => x.low.take (n-1)

def clean (x : BitSeq) : BitSeq := { x with low := trim x.sign x.prefixBits }

def testBit (x : BitSeq) (i : Nat) : Option Bool :=
  match x.len with
  | none => some (x.low.getD i x.sign)
  | some n => if i ≥ n then none else if i = n-1 then some x.sign else some (x.low.getD i x.sign)

/-- In the source the padding count is pos, even for an empty prefix.
List.update on a missing position leaves the list unchanged. -/
def setBit (x : BitSeq) (i : Nat) (b : Bool) : BitSeq :=
  let bs := if i < x.low.length then x.low else x.low ++ List.replicate i x.sign
  clean { x with low := bs.set i b }

def resize (len : Option Nat) (x : BitSeq) : BitSeq :=
  let y := x.clean
  match len with
  | none => { y with len }
  | some n =>
    if y.len.any (· ≤ n) then { y with len }
    else
      let bs := (y.low ++ [y.sign]).take n
      match bs.getLast? with
      | none => y
      | some s => clean ⟨len, s, bs.dropLast⟩

/-- Word.integerFromBoolList runs a multiply-and-add fold on the reverse
of the concrete prefix, complementing the bits for negative values. -/
def unsigned (bs : List Bool) : Int :=
  bs.reverse.foldl (fun n b => n * 2 + b.toInt) 0

def integer (s : Bool) (bs : List Bool) : Int :=
  if s then -(unsigned (bs.map Bool.not) + 1) else unsigned bs

def toInteger (x : BitSeq) : Int := integer x.sign x.clean.low

/-- Least-significant digit first, with no digit for zero. -/
def digits (n : Nat) : List Bool :=
  if n = 0 then [] else (n % 2 == 1) :: digits (n / 2)
termination_by n

def infinite : Int → BitSeq
  | .ofNat n => ⟨none, false, digits n⟩
  | .negSucc n => ⟨none, true, (digits n).map Bool.not⟩

def fromInteger (len : Option Nat) (i : Int) : BitSeq := resize len (infinite i)

/-- Append the explicit sign as the most significant bit. -/
def signedBits (s : Bool) (bs : List Bool) := BitVec.ofBoolListLE (bs ++ [s])

end BitSeq
end Silmaril.Logic.Lem.Library.Word
