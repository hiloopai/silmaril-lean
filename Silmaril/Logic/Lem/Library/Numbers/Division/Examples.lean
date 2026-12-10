module

public import Silmaril.Logic.Lem.Library.Numbers.Division.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

/-! # Signed observations of overloaded word and integer division -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Division.Examples
open Core Elaboration
open scoped Shallow

def files32 := lem_files% ["num.lem" => "
class ( NumIntegerDivision 'a )\x20
  val (div) [`numIntegerDivision`] : 'a -> 'a -> 'a
end
type integer
type int32
val int32Div : int32 -> int32 -> int32
declare isabelle target_rep function int32Div = infix `div`
declare hol      target_rep function int32Div i1 i2 = ((`word_div` i1 i2) : int32)
instance ( NumIntegerDivision int32 )\x20
  let (div) = int32Div
end
val integerDiv : integer -> integer -> integer
declare hol      target_rep function integerDiv = infix `/`
declare isabelle target_rep function integerDiv = infix `div`
instance ( NumIntegerDivision integer )\x20
  let (div) = integerDiv
end
val integerFromInt32 : int32 -> integer
declare isabelle target_rep function integerFromInt32 = `sint`
declare hol      target_rep function integerFromInt32 = `w2int`",
  "client.lem" => "
open import Num
val readings : int32 -> int32 -> integer * integer
let readings x y =
  (integerFromInt32 (x div y), (integerFromInt32 x) div (integerFromInt32 y))"]

def files64 := lem_files% ["num.lem" => "
class ( NumRemainder 'a )\x20
  val (mod) [`numRemainder`] : 'a -> 'a -> 'a
end
type integer
type int64
val int64Mod : int64 -> int64 -> int64
declare isabelle target_rep function int64Mod = infix `mod`
declare hol      target_rep function int64Mod i1 i2 = ((`word_mod` i1 i2) : int64)
instance ( NumRemainder int64 )\x20
  let (mod) = int64Mod
end
val integerMod : integer -> integer -> integer
declare hol      target_rep function integerMod = infix `%`
declare isabelle target_rep function integerMod = infix `mod`
instance ( NumRemainder integer )\x20
  let (mod) = integerMod
end
val integerFromInt64 : int64 -> integer
declare isabelle target_rep function integerFromInt64 = `sint`
declare hol      target_rep function integerFromInt64 = `w2int`",
  "client.lem" => "
open import Num
val readings : int64 -> int64 -> integer * integer
let readings x y =
  (integerFromInt64 (x mod y), (integerFromInt64 x) mod (integerFromInt64 y))"]

abbrev D := types .unit
variable (p : Profile)
def lib := catalogue p .unit
def policy :=
  ((Sites.rules (lib p)).union (lib p).rules rfl).union
    ((Classes.Adapter.rules p.target).union (Adapter.rules p.target (FixedTypes.extend .unit)) rfl) rfl
def hooks : Hooks (some (policy p)) D :=
  let numbers := (Sites.adapter (lib p) D).combine (lib p).adapter rfl
  let cls := (Classes.Adapter.adapter p.target D).combine (Adapter.adapter p.target (FixedTypes.extend .unit)) rfl
  (numbers.combine cls rfl).hooks

def scheme (a : Ty 0) : Scheme := ⟨0, .arr a (.arr a (.prod Scalar.integer Scalar.integer))⟩

def imported32 := Shallow.Parsed.link files32 (policy p) D (hooks p) (by cases p <;> lem_rfl)
def quotients : BitVec 32 → BitVec 32 → Int × Int :=
  ((Shallow.value? (imported32 p).development ["Client", "readings"] (scheme FixedTypes.int32)).get
    (by cases p <;> lem_rfl)).apply Fin.elim0

theorem quotients_eq (x y : BitVec 32) :
    quotients p x y = ((x.udiv y).toInt, p.quotient x.toInt y.toInt) := by cases p <;> lem_rfl

def imported64 := Shallow.Parsed.link files64 (policy p) D (hooks p) (by cases p <;> lem_rfl)
def remainders : BitVec 64 → BitVec 64 → Int × Int :=
  ((Shallow.value? (imported64 p).development ["Client", "readings"] (scheme FixedTypes.int64)).get
    (by cases p <;> lem_rfl)).apply Fin.elim0

theorem remainders_eq (x y : BitVec 64) :
    remainders p x y = ((x.umod y).toInt, p.remainder x.toInt y.toInt) := by cases p <;> lem_rfl

theorem quotient_agrees (x y : BitVec 32) (nz : y.toInt ≠ 0) :
    (quotients p x y).1 = (quotients p x y).2 ↔
      (0 ≤ x.toInt ∧ 0 < y.toInt) ∨ y.toInt = 1 ∨ x.toInt = 0 ∨ x = y := by
  rw [quotients_eq]
  exact quotient_iff p x y (by decide) nz

theorem remainder_agrees (x y : BitVec 64) (nz : y.toInt ≠ 0) :
    (remainders p x y).1 = (remainders p x y).2 ↔
      (0 < y.toInt ∧ (0 ≤ x.toInt ∨ y.toNat ∣ 2^64)) ∨ x.toInt = 0 ∨ x = y := by
  rw [remainders_eq]
  exact remainder_iff p x y nz

theorem atZero (x : BitVec 32) (y : BitVec 64) :
    quotients p x 0 = (0, p.quotient x.toInt 0) ∧
      remainders p y 0 = (y.toInt, p.remainder y.toInt 0) := by
  rw [quotients_eq, remainders_eq, (zero x).1, (zero y).2]
  exact ⟨rfl, rfl⟩

example : quotients p (-1) 2 = (2147483647, -1) := by
  rw [quotients_eq]; cases p <;> rfl

example : remainders p (-1) 2 = (1, 1) ∧ remainders p (-1) 3 = (0, 2) := by
  rw [remainders_eq, remainders_eq]; cases p <;> exact ⟨rfl, rfl⟩

end Silmaril.Logic.Lem.Library.Numbers.Division.Examples
