module

public import Silmaril.Logic.Lem.Library.Numbers.Powers.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The two Isabelle word powers applied through the source class -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Powers.Examples
open Core Elaboration
open scoped Shallow

def files32 := lem_files% ["num.lem" => "
class ( NumPow 'a )\x20
  val ( ** ) [`numPow`] : 'a -> nat -> 'a
end
type int32
val int32Pow : int32 -> nat -> int32
let {ocaml;hol} int32Pow = gen_pow 1 int32Mult
declare isabelle target_rep function int32Pow = infix `^`
instance ( NumPow int32 )\x20
  let ( ** ) = int32Pow
end",
  "client.lem" => "
open import Num
val pow32 : int32 -> nat -> int32
let pow32 x n = x ** n"]

def files64 := lem_files% ["num.lem" => "
class ( NumPow 'a )\x20
  val ( ** ) [`numPow`] : 'a -> nat -> 'a
end
type int64
val int64Pow : int64 -> nat -> int64
let {ocaml;hol} int64Pow = gen_pow 1 int64Mult
declare isabelle target_rep function int64Pow = infix `^`
instance ( NumPow int64 )\x20
  let ( ** ) = int64Pow
end",
  "client.lem" => "
open import Num
val pow64 : int64 -> nat -> int64
let pow64 x n = x ** n"]

abbrev D := types .unit
def lib := catalogue .isabelle .unit
def joined :=
  let cls := (Classes.Adapter.rules .isabelle).union (Adapter.rules .isabelle (FixedTypes.extend .unit)) rfl
  (Sites.rules lib).union (lib.rules.union cls rfl) rfl
def hooks : Hooks (some joined) D :=
  let cls := (Classes.Adapter.adapter .isabelle D).combine (Adapter.adapter .isabelle (FixedTypes.extend .unit)) rfl
  ((Sites.adapter lib D).combine (lib.adapter.combine cls rfl) rfl).hooks

def imported32 := lem_link% files32 with joined D hooks
def ref32 := lem_export% imported32.development ["Client", "pow32"] ⟨0, power FixedTypes.int32⟩

def pow32 : BitVec 32 → Nat → BitVec 32 := ref32.apply Fin.elim0

theorem modular32 (b : BitVec 32) (n : Nat) : pow32 b n = BitVec.ofNat 32 (b.toNat ^ n) := by
  rw [← word_eq]
  lem_rfl

def imported64 := lem_link% files64 with joined D hooks
def ref64 := lem_export% imported64.development ["Client", "pow64"] ⟨0, power FixedTypes.int64⟩

def pow64 : BitVec 64 → Nat → BitVec 64 := ref64.apply Fin.elim0

theorem modular64 (b : BitVec 64) (n : Nat) : pow64 b n = BitVec.ofNat 64 (b.toNat ^ n) := by
  rw [← word_eq]
  lem_rfl

example : pow32 2 32 = 0 := by rw [modular32]; decide +kernel
example : pow64 2 32 ≠ 0 := by rw [modular64]; decide +kernel

example (q r : Int → Int) : rational (.hol q r) (3 : Rat) 0 (-2) ≠ rational .isabelle () 0 (-2) := by
  rw [Ne, rational_agrees_iff]
  decide +kernel

end Silmaril.Logic.Lem.Library.Numbers.Powers.Examples
