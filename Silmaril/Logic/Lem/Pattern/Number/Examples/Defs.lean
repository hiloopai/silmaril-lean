module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Shallow.Targets

/-! # A parsed int32 match under both Standard policies

The reduced preludes retain the three relevant fields from reMs Lem
3802cb04 (NOTICES/Lem/LICENSE). The first row overlaps the second.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Number.Examples
open Core Elaboration Library.Numbers.FixedTypes
open scoped Shallow

def sources := lem_files% [
  "basic_classes.lem" => "class (Ord 'a) val (<=) [`isLessEqual`] : 'a -> 'a -> bool end",
  "num.lem" => "open import Basic_classes
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
class (NumMinus 'a) val (-) [`numMinus`] : 'a -> 'a -> 'a end
type int32
val int32FromNumeral : numeral -> int32
val int32LessEqual : int32 -> int32 -> bool
val int32Minus : int32 -> int32 -> int32
instance (Numeral int32) let fromNumeral n = int32FromNumeral n end
instance (Ord int32) let (<=) = int32LessEqual end
instance (NumMinus int32) let (-) = int32Minus end",
  "offset.lem" => "open import Num
val priority : int32 -> int32
let priority (v : int32) = match v with x + 15 -> x | y + 7 -> y | _ -> v end
"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def project (isa : Bool) := sources.standard (target isa) (by cases isa <;> lem_rfl)

abbrev sig : Scheme := ⟨0, int32.arr int32⟩

def ref (isa : Bool) :=
  (Shallow.value? (project isa).development ["Offset", "priority"] sig).get (by cases isa <;> lem_rfl)

theorem saved (isa : Bool) : ((project isa).development.world.bodyAt (ref isa).key).isSome := by
  cases isa <;> lem_rfl

def asWords (isa : Bool) (f : @Val 0 (project isa).prepared.types Fin.elim0 sig.body) :
    BitVec 32 → BitVec 32 :=
  cast (congrArg (fun D => @Val 0 D Fin.elim0 sig.body) (project isa).prepared.rationals.eq_types.symm) f

def priority (isa : Bool) := asWords isa ((ref isa).apply Fin.elim0)

/-- Independent signed test in source order. -/
def ordered (x : BitVec 32) : BitVec 32 :=
  if 15 ≤ x.toInt then x - 15#32 else if 7 ≤ x.toInt then x - 7#32 else x

/-- The pin splits at the smaller threshold, then tests the residual. -/
def splitAtSeven (x : BitVec 32) : BitVec 32 :=
  if 7 ≤ x.toInt then
    let y := x - 7#32
    if 8 ≤ y.toInt then y - 8#32 else y
  else x

end Silmaril.Logic.Lem.Pattern.Number.Examples
