module

public import Silmaril.Logic.Lem.Library.Numbers.Integral

/-! # Byte codes and decimal conversion in String_extra at Lem 3802cb0 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings

open Core

/-- The CHR argument for the least significant decimal digit. -/
def digit (n : Nat) : UInt8 := (n % 10 + 48).toUInt8

/-- The two Lem helpers share this equation. The conversion from natural
to nat in the second helper preserves the unbounded value. -/
def digits (n : Nat) (acc : List UInt8) : List UInt8 :=
  if n = 0 then acc else digits (n / 10) (digit n :: acc)
termination_by n

def decimal (n : Nat) : List UInt8 :=
  if n = 0 then [48] else digits n []

/-- HOL4 numposrep.n2l 10 counts zero as one digit, least significant first. -/
def n2l (n : Nat) : List Nat :=
  if n < 10 then [n % 10] else n % 10 :: n2l (n / 10)
termination_by n

/-- ASCIInumbers.HEX, including the two branches outside decimal digits. -/
def hex (d : Nat) : UInt8 :=
  if d < 10 then (48 + d).toUInt8 else if d < 16 then (65 + (d - 10)).toUInt8 else 0

def numToDecString (n : Nat) : List UInt8 := ((n2l n).map hex).reverse

variable (base : TypeModel)

def ord : Numbers.Op (Scalar.types base) :=
  ⟨"String_extra", "ord", .arr Scalar.char .nat, UInt8.toNat⟩

/-- Isabelle takes the low eight bits. Use the same total function for HOL4,
whose abstraction law specifies the result only for n < 256. -/
def chr : Numbers.Op (Scalar.types base) :=
  ⟨"String_extra", "chr", .arr .nat Scalar.char, Nat.toUInt8⟩

def fromNat : Numbers.Op (Scalar.types base) :=
  ⟨"String_extra", "stringFromNat", .arr .nat Scalar.string, decimal⟩

def fromNatural : Numbers.Op (Scalar.types base) :=
  ⟨"String_extra", "stringFromNatural", .arr Scalar.natural Scalar.string, decimal⟩

/-- Only specifications lacking an active Lem body on the selected prover. -/
def operations (p : Numbers.Profile) : List (Numbers.Op (Scalar.types base)) :=
  match p with
  | .hol .. => [ord base, chr base, fromNat base, fromNatural base]
  | .isabelle => [ord base, chr base]

end Silmaril.Logic.Lem.Library.Strings
