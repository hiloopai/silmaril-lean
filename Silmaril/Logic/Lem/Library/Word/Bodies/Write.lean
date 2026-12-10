module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Digits
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Checking the signed writer after the digit recursion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow

set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def writeSite :=
  let d := withDigits s t
  let w := d.add ["Num","integerLess"] (a := ⟨0,int.arr (int.arr .bool)⟩)
    (d.scalarTerm (.comparison .integer .lt))
  w.numeral .integer (factory true)

@[inline] def writeBitsBody := (success ((writeSite s t).check
  ((binding? Text.boolListFromInteger "boolListFromInteger").get (by lem_rfl))
  (int.arr signedBits) true (writeNames true)) (by lem_rfl)).val

def writeBits : Int → Bool × List Bool := (writeSite s t).eval (writeBitsBody s t)

def withWriteBits := (writeSite s t).publish ["Word", "boolListFromInteger"] (writeBitsBody s t)

@[inline] def writeSeqBody := (success ((withWriteBits s t).check
  ((binding? Text.bitSeqFromInteger "bitSeqFromInteger").get (by lem_rfl))
  ((opt .nat).arr (int.arr seq)) true (writeNames true)) (by lem_rfl)).val

def writeSeq : Den base (opt .nat) → Int → Den base seq :=
  (withWriteBits s t).eval (writeSeqBody s t)

end Silmaril.Logic.Lem.Library.Word.Bodies
