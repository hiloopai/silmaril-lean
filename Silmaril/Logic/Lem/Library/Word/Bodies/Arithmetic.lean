module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Write
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # The two higher-order arithmetic bindings in Word -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow
set_option maxRecDepth 60000

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

abbrev unaryTy := (int.arr int).arr (seq.arr seq)
abbrev binaryTy := (int.arr (int.arr int)).arr (seq.arr (seq.arr seq))
abbrev maxTy : Ty 0 := .arr .nat (.arr .nat .nat)
abbrev byTy : Ty 0 := .arr (.arr .nat (.arr .nat .bool)) maxTy

/-- Select only the reader export from its complete checked definition extension. -/
def arithmeticSite : Site s t :=
  let key := ["Word","integerFromBitSeq"]
  let r := (withReadBits s t).publish key (readSeqBody s t)
  let w := (withWriteBits s t).publish ["Word","bitSeqFromInteger"] (writeSeqBody s t)
  w.batch (fun k => if k = key then r.world.lookup k else none) r.runtime r.world.symbolEq

def opNames : Namespace :=
  (visible true).overlay (.table ["Word"]
    [("integerFromBitSeq",["Word","integerFromBitSeq"]), ("bitSeqFromInteger",["Word","bitSeqFromInteger"]),
     ("maxByLessEqual",["Basic_classes","maxByLessEqual"]), ("defaultMax",["Basic_classes","defaultMax"]),
     ("max",["Num","natMax"])] [] {})

def selectedMax? {ss} (src : Parsed ss) (t : Surface.Target) : Option Recursion.Source.Binding :=
  src.val.findSome? fun file => file.decls.findSome? fun d =>
    if active t d.val then match d.val with
      | .value (.plain _ b) | .value (.inline _ b) => some b
      | _ => none
    else none

@[inline] def maxByBody := (success ((arithmeticSite s t).check
  ((selectedMax? Text.maxByLessEqual .hol).get (by lem_rfl)) byTy true opNames) (by lem_rfl)).val

/-- Isabelle inlines the conditional. Its checked term is unchanged. -/
theorem maxBy_inline : (arithmeticSite s t).check
    ((selectedMax? Text.maxByLessEqual .isabelle).get (by lem_rfl)) byTy true opNames = .ok (maxByBody s t) := by lem_rfl

def withMaxBy := (arithmeticSite s t).publish ["Basic_classes","maxByLessEqual"] (maxByBody s t)

@[inline] def defaultMaxBody := (success ((withMaxBy s t).check
  ((selectedMax? Text.defaultMax .hol).get (by lem_rfl)) maxTy true opNames) (by lem_rfl)).val

def withDefaultMax := (withMaxBy s t).publish ["Basic_classes","defaultMax"] (defaultMaxBody s t)

@[inline] def maxBody := (success ((withDefaultMax s t).check
  ((selectedMax? Text.natMax .hol).get (by lem_rfl)) maxTy true opNames) (by lem_rfl)).val

def withMax := (withDefaultMax s t).publish ["Num","natMax"] (maxBody s t)

@[inline] def unaryBody := (success ((arithmeticSite s t).check
  ((binding? Text.bitSeqArithUnaryOp "bitSeqArithUnaryOp").get (by lem_rfl)) unaryTy true opNames) (by lem_rfl)).val

@[inline] def binaryBody := (success ((withMax s t).check
  ((binding? Text.bitSeqArithBinOp "bitSeqArithBinOp").get (by lem_rfl)) binaryTy true opNames) (by lem_rfl)).val

def unary : (Int → Int) → Den base seq → Den base seq :=
  (arithmeticSite s t).eval (unaryBody s t)

def binary : (Int → Int → Int) → Den base seq → Den base seq → Den base seq :=
  (withMax s t).eval (binaryBody s t)

end Silmaril.Logic.Lem.Library.Word.Bodies
