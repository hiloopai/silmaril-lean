module

public import Silmaril.Logic.Lem.Library.Numbers.Division.Examples
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

/-! # Overloaded word numerals, negation and signed comparison in both target rooms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Division.Literals
open Core Elaboration
open Examples (D lib)
open scoped Shallow

def files := lem_files% ["num.lem" => "
class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumNegate 'a )\x20
  val ~ [`numNegate`] : 'a -> 'a\x20
end
class ( NumIntegerDivision 'a )\x20
  val (div) [`numIntegerDivision`] : 'a -> 'a -> 'a
end
type int32
val int32FromNumeral : numeral -> int32
declare isabelle target_rep function int32FromNumeral n = ((`word_of_int` n) : int32)
declare hol      target_rep function int32FromNumeral n = ((`n2w` n) : int32)
instance (Numeral int32)
  let fromNumeral n = int32FromNumeral n
end
val int32Less : int32 -> int32 -> bool
declare isabelle target_rep function int32Less = `word_sless`
declare hol      target_rep function int32Less = infix `<`
val int32Negate : int32 -> int32
declare isabelle target_rep function int32Negate i = `-` i
declare hol      target_rep function int32Negate i = ((`-` i) : int32)
instance (NumNegate int32)
  let ~ = int32Negate
end
val int32Div : int32 -> int32 -> int32
declare isabelle target_rep function int32Div = infix `div`
declare hol      target_rep function int32Div i1 i2 = ((`word_div` i1 i2) : int32)
instance ( NumIntegerDivision int32 )\x20
  let (div) = int32Div
end
",
  "client.lem" => "
open import Num
val high : int32
let high = (~4294967297) div 2
assert positive : int32Less 0 high
assert negative : int32Less high 0"]

variable (p : Profile)

def hooks : Hooks (some (Examples.policy p)) D :=
  let a := (Sites.rules (lib p)).union (lib p).rules rfl
  let cls := Classes.Adapter.rules p.target
  let sc := Adapter.rules p.target (FixedTypes.extend .unit)
  let both := Component.right (D := D) (a := a) (b := cls.union sc rfl) rfl
  let clsIn := (Component.left (a := cls) (b := sc) rfl).trans both
  let scalarIn := (Component.right (a := cls) (b := sc) rfl).trans both
  (Classes.Adapter.numerals clsIn scalarIn rfl).orElse (Examples.hooks p)

def imported := Shallow.Parsed.link files (Examples.policy p) D (hooks p) (by cases p <;> lem_rfl)

def high : BitVec 32 :=
  ((Shallow.value? (imported p).development ["Client", "high"] ⟨0, FixedTypes.int32⟩).get
    (by cases p <;> lem_rfl)).apply Fin.elim0

/-- Conversion wraps the magnitude before the selected unary negation. -/
theorem evaluation : high p = (-(BitVec.ofNat 32 4294967297)).udiv (BitVec.ofNat 32 2) := by
  cases p <;> lem_rfl

theorem high_eq : high p = 2147483647 := by rw [evaluation]; decide +kernel

def claim (positive : Bool) := Shallow.namedClaim (imported p).development
  ["Client", if positive then "positive" else "negative"] (by cases p <;> cases positive <;> lem_rfl)

theorem answer (positive : Bool) : (claim p positive).claim.run = positive := by
  cases p <;> cases positive <;> lem_rfl

attribute [local irreducible] imported

open Development HOL4.FromLem

theorem hol4_iff (V : Family.Supply) (positive : Bool) :
    ((hol4 V).I.obj (adapted (imported p).development)).Entails ∅
      (Family.sentence V (assertion (claim p positive).claim)) ↔ positive = true :=
  (native_target_iff (claim p positive) ((toHOL4 V).ρ.app _) (hol4_expansive V _)).symm.trans
    (congrArg (· = true) (answer p positive)).to_iff

theorem isabelle_iff (positive : Bool) :
    (isabelle.I.obj (adapted (imported p).development)).Entails ∅
      (ToIsabelle.translate (assertion (claim p positive).claim)) ↔ positive = true :=
  (native_target_iff (claim p positive) (toIsabelle.ρ.app _) (isabelle_expansive _)).symm.trans
    (congrArg (· = true) (answer p positive)).to_iff

end Silmaril.Logic.Lem.Library.Numbers.Division.Literals
