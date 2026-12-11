module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Dependencies
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Original Word definitions with the checked list imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Compiled
open Core Elaboration Shallow

set_option maxRecDepth 60000

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

@[inline] def bitSeqNotBody :=
  (success ((Dependencies.withDest_init s t).check ((binding? Text.bitSeqNot "bitSeqNot").get (by lem_rfl))
    (seq.arr seq)) (by lem_rfl)).val

def bitSeqNot := (Dependencies.withDest_init s t).eval (bitSeqNotBody s t)

def withBitSeqNot := (Dependencies.withDest_init s t).publish ["Word","bitSeqNot"] (bitSeqNotBody s t)

@[inline] def cleanBitSeqBody :=
  (success ((Dependencies.withDest_init s t).check ((binding? Text.cleanBitSeq "cleanBitSeq").get (by lem_rfl))
    (seq.arr seq)) (by lem_rfl)).val

def cleanBitSeq := (Dependencies.withDest_init s t).eval (cleanBitSeqBody s t)

def withCleanBitSeq := (Dependencies.withDest_init s t).publish ["Word","cleanBitSeq"] (cleanBitSeqBody s t)

@[inline] def bitSeqArithmeticShiftRightBody :=
  (success ((withCleanBitSeq s t).check ((binding? Text.bitSeqArithmeticShiftRight "bitSeqArithmeticShiftRight").get (by lem_rfl))
    (seq.arr (.arr .nat seq))) (by lem_rfl)).val

def bitSeqArithmeticShiftRight := (withCleanBitSeq s t).eval (bitSeqArithmeticShiftRightBody s t)

def withBitSeqArithmeticShiftRight := (withCleanBitSeq s t).publish ["Word","bitSeqArithmeticShiftRight"] (bitSeqArithmeticShiftRightBody s t)

@[inline] def bitSeqFromBoolListBody :=
  (success ((Dependencies.withDest_init s t).check ((binding? Text.bitSeqFromBoolList "bitSeqFromBoolList").get (by lem_rfl))
    (bits.arr (opt seq))) (by lem_rfl)).val

def bitSeqFromBoolList := (Dependencies.withDest_init s t).eval (bitSeqFromBoolListBody s t)

def withBitSeqFromBoolList := (Dependencies.withDest_init s t).publish ["Word","bitSeqFromBoolList"] (bitSeqFromBoolListBody s t)

@[inline] def resizeBitSeqBody :=
  (success ((withCleanBitSeq s t).check ((binding? Text.resizeBitSeq "resizeBitSeq").get (by lem_rfl))
    ((opt .nat).arr (seq.arr seq))) (by lem_rfl)).val

def resizeBitSeq := (withCleanBitSeq s t).eval (resizeBitSeqBody s t)

def withResizeBitSeq := (withCleanBitSeq s t).publish ["Word","resizeBitSeq"] (resizeBitSeqBody s t)

end Silmaril.Logic.Lem.Library.Word.Bodies.Compiled
