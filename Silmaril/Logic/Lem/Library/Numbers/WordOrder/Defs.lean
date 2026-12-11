module

public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Library.Numbers.Read
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The signed word comparisons and absolute values selected by Lem Num

Declarations from Lem 3802cb0. Each excerpt binds the less-than-or-equal
field of the corresponding Ord instance directly. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.WordOrder
open Core Elaboration FixedTypes
open scoped Shallow

abbrev D := types .unit

def policy (p : Profile) :=
  let C := catalogue p .unit
  let num := (Sites.adapter C D).combine C.adapter rfl
  let a := Classes.Adapter.rules p.target
  let b := Adapter.rules p.target (FixedTypes.extend .unit)
  let cls : Elaboration.Adapter (a.union b rfl) D := fun r i =>
    let c := (Component.left (a := a) (b := b) rfl).trans i
    let s := (Component.right (a := a) (b := b) rfl).trans i
    (Classes.Adapter.numerals c s rfl).orElse
      (((Classes.Adapter.adapter p.target D).combine (Adapter.adapter p.target _) rfl) r i)
  (num.combine cls rfl).combine (Directives.Linker.adapter p.target D) rfl

def files32 := lem_files% ["num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumNegate 'a )\x20
  val ~ [`numNegate`] : 'a -> 'a\x20
end
type int32\x20
val int32FromNumeral : numeral -> int32
declare isabelle target_rep function int32FromNumeral n = ((`word_of_int` n) : int32)
declare hol      target_rep function int32FromNumeral n = ((`n2w` n) : int32)
instance (Numeral int32)
  let fromNumeral n = int32FromNumeral n
end
val int32Less : int32 -> int32 -> bool
val int32LessEqual : int32 -> int32 -> bool
val int32Greater : int32 -> int32 -> bool
val int32GreaterEqual : int32 -> int32 -> bool
declare isabelle target_rep function int32Less = `word_sless`
declare hol      target_rep function int32Less = infix `<`\x20
declare isabelle target_rep function int32LessEqual = `word_sle`
declare hol      target_rep function int32LessEqual = infix `<=`\x20
let inline {isabelle} int32Greater x y = int32Less y x
declare hol      target_rep function int32Greater = infix `>`\x20
let inline {isabelle} int32GreaterEqual x y = int32LessEqual y x
declare hol      target_rep function int32GreaterEqual = infix `>=`\x20
let (<=) = int32LessEqual
val int32Negate : int32 -> int32
declare isabelle target_rep function int32Negate i = `-` i
declare hol      target_rep function int32Negate i = ((`-` i) : int32)
instance (NumNegate int32)
  let ~ = int32Negate
end
val int32Abs : int32 -> int32
let int32Abs i = (if 0 <= i then i else ~i)"]

def linked32 (p : Profile) := linkFilesWith _ D (policy p).hooks files32.val

def gt32 : Op D := ⟨"Num", "int32Greater", comparison int32, fun x y => decide (y.toInt < x.toInt)⟩
def ge32 : Op D := ⟨"Num", "int32GreaterEqual", comparison int32, fun x y => decide (y.toInt ≤ x.toInt)⟩
def abs32 : Op D := ⟨"Num", "int32Abs", int32.arr int32, BitVec.abs⟩

def read32 (p : Profile) (e : Op D) := (linked32 p).toOption.bind e.read?

def files64 := lem_files% ["num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumNegate 'a )\x20
  val ~ [`numNegate`] : 'a -> 'a\x20
end
type int64
val int64FromNumeral : numeral -> int64
declare isabelle target_rep function int64FromNumeral n = ((`word_of_int` n) : int64)
declare hol      target_rep function int64FromNumeral n = ((`n2w` n) : int64)
instance (Numeral int64)
  let fromNumeral n = int64FromNumeral n
end
val int64Less : int64 -> int64 -> bool
val int64LessEqual : int64 -> int64 -> bool
val int64Greater : int64 -> int64 -> bool
val int64GreaterEqual : int64 -> int64 -> bool
declare isabelle target_rep function int64Less = `word_sless`
declare hol      target_rep function int64Less = infix `<`\x20
declare isabelle target_rep function int64LessEqual = `word_sle`
declare hol      target_rep function int64LessEqual = infix `<=`\x20
let inline {isabelle} int64Greater x y = int64Less y x
declare hol      target_rep function int64Greater = infix `>`\x20
let inline {isabelle} int64GreaterEqual x y = int64LessEqual y x
declare hol      target_rep function int64GreaterEqual = infix `>=`\x20
let (<=) = int64LessEqual
val int64Negate : int64 -> int64
declare isabelle target_rep function int64Negate i = `-` i
declare hol      target_rep function int64Negate i = ((`-` i) : int64)
instance (NumNegate int64)
  let ~ = int64Negate
end
val int64Abs : int64 -> int64
let int64Abs i = (if 0 <= i then i else ~i)"]

def linked64 (p : Profile) := linkFilesWith _ D (policy p).hooks files64.val

def gt64 : Op D := ⟨"Num", "int64Greater", comparison int64, fun x y => decide (y.toInt < x.toInt)⟩
def ge64 : Op D := ⟨"Num", "int64GreaterEqual", comparison int64, fun x y => decide (y.toInt ≤ x.toInt)⟩
def abs64 : Op D := ⟨"Num", "int64Abs", int64.arr int64, BitVec.abs⟩

def read64 (p : Profile) (e : Op D) := (linked64 p).toOption.bind e.read?

end Silmaril.Logic.Lem.Library.Numbers.WordOrder
