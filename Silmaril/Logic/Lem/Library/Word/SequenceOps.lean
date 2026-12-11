module

public import Silmaril.Logic.Lem.Library.Word.SequenceLaws
public import Silmaril.Logic.Lem.Library.Numbers.Integral

/-! # Reference operations on signed sequences in Word.lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.BitSeq

def joinLen (x y : BitSeq) := do
  return max (← x.len) (← y.len)

def unary (f : Int → Int) (x : BitSeq) := fromInteger x.len (f x.toInteger)

def binary (f : Int → Int → Int) (x y : BitSeq) :=
  fromInteger (joinLen x y) (f x.toInteger y.toInteger)

/-- The source uses Num.integerDiv and Num.integerMod here. In particular
Word.bitSeqDiv rounds down, unlike Machine_word.signedDivide. -/
def divide (p : Numbers.Profile) := binary p.quotient
def modulo (p : Numbers.Profile) := binary p.remainder

/-- Observe the signed sequence modulo the size of a machine word. -/
def machine (n : Nat) (x : BitSeq) : BitVec n := .ofInt n x.toInteger

def logical : LogicOp → Bool → Bool → Bool
  | .land => Bool.and
  | .lor => Bool.or
  | .lxor => Bool.xor

def complement (x : BitSeq) := BitSeq.mk x.len (!x.sign) (x.low.map Bool.not)

def combine (op : Bool → Bool → Bool) (x y : BitSeq) : BitSeq :=
  let a := x.clean
  let b := y.clean
  let k := max a.low.length b.low.length
  clean ⟨joinLen x y, op a.sign b.sign, (a.boolList k).zipWith op (b.boolList k)⟩

/-- The sign is retained, even after shifting a finite sequence. -/
def shiftLeft (x : BitSeq) (n : Nat) : BitSeq :=
  clean {x with low := List.replicate n false ++ x.low}

def shiftArithmetic (x : BitSeq) (n : Nat) : BitSeq :=
  clean {x with low := x.clean.low.drop n}

/-- For positive shifts Word appends *the whole length* of sign padding
after dropping low bits, then clears the sign and cleans again. -/
def shiftLogical (x : BitSeq) (n : Nat) : BitSeq :=
  if n = 0 then x.clean else
    match x.len with
    | none => shiftArithmetic x n
    | some l => clean ⟨some l, false, x.clean.low.drop n ++ List.replicate l x.sign⟩

theorem binary_finite (f : Int → Int → Int) (x y : BitSeq) {m n}
    (hx : x.len = some m) (hy : y.len = some n) (pos : 0 < max m n) :
    (binary f x y).toInteger = (BitVec.ofInt (max m n) (f x.toInteger y.toInteger)).toInt := by
  rw [binary, show joinLen x y = some (max m n) by simp [joinLen, hx, hy]]
  exact (fromInteger_finite _ pos).2

theorem binary_unbounded (f : Int → Int → Int) (x y : BitSeq)
    (h : x.len = none ∨ y.len = none) :
    (binary f x y).toInteger = f x.toInteger y.toInteger := by
  have unbounded : joinLen x y = none := by rcases h with h|h <;> simp [joinLen, h]
  rw [binary, unbounded, fromInteger_unbounded]

theorem complement_twice (x : BitSeq) : complement (complement x) = x := by
  simp [complement, List.map_map, Function.comp_def]

end Silmaril.Logic.Lem.Library.Word.BitSeq
