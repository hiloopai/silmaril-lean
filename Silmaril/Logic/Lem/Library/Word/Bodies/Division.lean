module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Arithmetic
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Word's two arithmetic bindings with profile-dependent zero cases -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow
set_option maxRecDepth 60000

inductive Division where
  | quot | rem
  deriving DecidableEq

namespace Division
variable {base} (s : Representation.Shapes (Scalar.types base)) (p : Numbers.Profile)

def divSource := lem_files% ["word.lem" =>
"val bitSeqDiv : bitSequence -> bitSequence -> bitSequence
let bitSeqDiv bs1 bs2 = bitSeqArithBinOp integerDiv bs1 bs2"]

def modSource := lem_files% ["word.lem" =>
"val bitSeqMod : bitSequence -> bitSequence -> bitSequence
let bitSeqMod bs1 bs2 = bitSeqArithBinOp integerMod bs1 bs2"]

def name : Division → String
  | .quot => "bitSeqDiv"
  | .rem => "bitSeqMod"

def inputs : Division → List Surface.File
  | .quot => divSource.val
  | .rem => modSource.val

def numName : Division → String
  | .quot => "integerDiv"
  | .rem => "integerMod"

def op : Division → Int → Int → Int
  | .quot => p.quotient
  | .rem => p.remainder

abbrev ty := seq.arr (seq.arr seq)
def numbers (base : TypeModel) (p : Numbers.Profile) : Numbers.Catalogue (Scalar.types base) :=
  ⟨p.target, [], Numbers.integral p base⟩

variable (d : Division)

def entry (base : TypeModel) (p : Numbers.Profile) : Numbers.Op (Scalar.types base) :=
  ⟨"Num",d.numName,Numbers.binary int,d.op p⟩

theorem found : (numbers base p).lookup ["Num",d.numName] = some (d.entry base p) := by
  cases d <;> lem_rfl

/-- Make the integer operator available only through its typed catalogue reference. -/
def parent : Site s p.target :=
  let w := (withMax s p.target).publish ["Word","bitSeqArithBinOp"] (binaryBody s p.target)
  let v := w.batch (fun _ => none) (numbers base p).model
  let e := d.entry base p
  let u := e.body (C := numbers base p) (List.mem_of_find?_eq_some (found p d))
  v.publish e.key (u.map Hom.right)

def names : Namespace :=
  opNames.overlay (.table ["Word"] [("bitSeqArithBinOp", ["Word","bitSeqArithBinOp"]),
    (d.numName, ["Num",d.numName])] [] {})

def binding : Division → Recursion.Source.Binding
  | .quot => (binding? divSource "bitSeqDiv").get (by lem_rfl)
  | .rem => (binding? modSource "bitSeqMod").get (by lem_rfl)

def lower (b : Recursion.Source.Binding) := (d.parent s p).check b ty false d.names

@[inline] def term := (success (d.lower s p d.binding) (by cases d <;> lem_rfl)).val

def run : Den base seq → Den base seq → Den base seq := (d.parent s p).eval (d.term s p)

end Division
end Silmaril.Logic.Lem.Library.Word.Bodies
