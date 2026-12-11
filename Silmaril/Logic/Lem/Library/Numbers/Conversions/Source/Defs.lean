module

public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Division.Literals
public import Silmaril.Logic.Lem.Library.Numbers.Read
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Ordinary int32 and int64 conversions from Num

Declarations from Lem 3802cb0 with the less-than field of Ord integer
bound directly. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Conversions.Source
open Core Elaboration FixedTypes
open scoped Shallow

def files := lem_files% ["num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumNegate 'a )\x20
  val ~ [`numNegate`] : 'a -> 'a\x20
end
type natural
type int
type integer
type int32\x20
type int64
val int32Negate : int32 -> int32
instance (NumNegate int32)
  let ~ = int32Negate
end
val int64Negate : int64 -> int64
instance (NumNegate int64)
  let ~ = int64Negate
end
val integerFromNumeral : numeral -> integer
instance (Numeral integer)
  let fromNumeral n = integerFromNumeral n
end
val integerLess : integer -> integer -> bool
let (<) = integerLess
val integerFromInt : int -> integer
val integerFromInt32 : int32 -> integer
val integerFromInt64 : int64 -> integer
val naturalFromInteger : integer -> natural
val int32FromNatural : natural -> int32
val int32FromInteger : integer -> int32
let int32FromInteger i = (
  let abs_int32 = int32FromNatural (naturalFromInteger i) in
  if (i < 0) then (~ abs_int32) else abs_int32\x20
)
declare isabelle target_rep function int32FromInteger i = ((`word_of_int` i) : int32)
val int32FromInt : int -> int32
let int32FromInt i = int32FromInteger (integerFromInt i)
declare isabelle target_rep function int32FromInt i = ((`word_of_int` i) : int32)
val int32FromInt64 : int64 -> int32
let int32FromInt64 i = int32FromInteger (integerFromInt64 i)
declare hol      target_rep function int32FromInt64 i = ((`sw2sw` i) : int32)
declare isabelle target_rep function int32FromInt64 i = ((`scast` i) : int32)
val int64FromNatural : natural -> int64
val int64FromInteger : integer -> int64
let int64FromInteger i = (
  let abs_int64 = int64FromNatural (naturalFromInteger i) in
  if (i < 0) then (~ abs_int64) else abs_int64\x20
)
declare isabelle target_rep function int64FromInteger i = ((`word_of_int` i) : int64)
val int64FromInt : int -> int64
let int64FromInt i = int64FromInteger (integerFromInt i)
declare isabelle target_rep function int64FromInt i = ((`word_of_int` i) : int64)
val int64FromInt32 : int32 -> int64
let int64FromInt32 i = int64FromInteger (integerFromInt32 i)
declare hol      target_rep function int64FromInt32 i = ((`sw2sw` i) : int64)
declare isabelle target_rep function int64FromInt32 i = ((`scast` i) : int64)"]

abbrev D := Numbers.types .unit

def linked (p : Profile) := linkFilesWith _ D (Division.Literals.hooks p) files.val

/-- These equations observe the exports. None of the six keys is a primitive. -/
def fromInteger32 : Op D := ⟨"Num", "int32FromInteger", Scalar.integer.arr int32, BitVec.ofInt 32⟩
def fromInteger64 : Op D := ⟨"Num", "int64FromInteger", Scalar.integer.arr int64, BitVec.ofInt 64⟩
def fromInt32 : Op D := ⟨"Num", "int32FromInt", Scalar.int.arr int32, BitVec.ofInt 32⟩
def fromInt64 : Op D := ⟨"Num", "int64FromInt", Scalar.int.arr int64, BitVec.ofInt 64⟩
def narrow : Op D := ⟨"Num", "int32FromInt64", int64.arr int32, BitVec.signExtend 32⟩
def widen : Op D := ⟨"Num", "int64FromInt32", int32.arr int64, BitVec.signExtend 64⟩

def conversions : List (Op D) :=
  [fromInteger32, fromInteger64, fromInt32, fromInt64, narrow, widen]

/-- Read the source export in the given target selection, without a default. -/
def read (p : Profile) (e : Op D) := (linked p).toOption.bind e.read?

end Silmaril.Logic.Lem.Library.Numbers.Conversions.Source
