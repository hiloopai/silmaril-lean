module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Arithmetic
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # The original bitwise combiner and its paired-list import

Word (120, 133–148) at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow
open Recursion.Spine.Ordered.Boundary.Examples (both bothTy opTy)
set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def Text.bitSeqBinop := lem_files% ["word.lem" =>
"val bitSeqBinop : (bool -> bool -> bool) -> bitSequence -> bitSequence -> bitSequence
let bitSeqBinop binop bs1 bs2 = (
  let (BitSeq len1 s1 bl1) = cleanBitSeq bs1 in
  let (BitSeq len2 s2 bl2) = cleanBitSeq bs2 in

  let len = match (len1, len2) with
    | (Just l1, Just l2) -> Just (max l1 l2)
    | _ -> Nothing
  end in
  let s = binop s1 s2 in
  let bl = bitSeqBinopAux binop s1 bl1 s2 bl2 in
  cleanBitSeq (BitSeq len s bl)
)"]

abbrev combineTy := opTy.arr (seq.arr (seq.arr seq))

/-- Import the closed function recovered from the Standard run on the
original recursive helper. Its type mentions only booleans and lists. -/
def combineSite : Site s t :=
  let e : @Model (Scalar.types base) (single ⟨0,bothTy⟩) :=
    fun | _, .fresh, _ => both (t == .isabelle)
  let names : Key → Option (Entry (single ⟨0,bothTy⟩)) := fun k =>
    if k = ["Word","bitSeqBinopAux"] then some ⟨_,.fresh⟩ else none
  (withMax s t).batch names e (Single.symbolEq _)

def combineNames := opNames.overlay (.table ["Word"] [("bitSeqBinopAux", ["Word","bitSeqBinopAux"])] [] {})

@[inline] def combineBody := (success ((combineSite s t).check
  ((binding? Text.bitSeqBinop "bitSeqBinop").get (by lem_rfl)) combineTy false combineNames) (by lem_rfl)).val

def combine : (Bool → Bool → Bool) → Den base seq → Den base seq → Den base seq :=
  (combineSite s t).eval (combineBody s t)

namespace Bitwise

def source := lem_files% ["word.lem" =>
"let bitSeqAnd = bitSeqBinop (&&)
let bitSeqOr = bitSeqBinop (||)
let bitSeqXor = bitSeqBinop xor"]

def name : LogicOp → String
  | .land => "bitSeqAnd" | .lor => "bitSeqOr" | .lxor => "bitSeqXor"

abbrev ty := seq.arr (seq.arr seq)

def operators : List Boolean.Op := [.bin .conj, .bin .disj, .bin .xor]

def names : Namespace :=
  .table ["Word"] (("bitSeqBinop",["Word","bitSeqBinop"]) :: operators.map (fun e => (e.names.1,e.key))) [] {}

def parent : Site s t :=
  let w := (combineSite s t).publish ["Word","bitSeqBinop"] (combineBody s t)
  w.batch (fun k => (operators.find? (fun e => e.key == k)).map Boolean.entry)
    (@Boolean.model (Scalar.types base)) boolIds

def binding (op : LogicOp) := (binding? source (name op)).get (by cases op <;> lem_rfl)

def lower (b : Recursion.Source.Binding) := (parent s t).check b ty false names

@[inline] def term (op : LogicOp) :=
  (success (lower s t (binding op)) (by cases op <;> lem_rfl)).val

def run (op : LogicOp) : Den base seq → Den base seq → Den base seq := (parent s t).eval (term s t op)

end Bitwise

end Silmaril.Logic.Lem.Library.Word.Bodies
