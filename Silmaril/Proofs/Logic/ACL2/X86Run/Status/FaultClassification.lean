module

public import Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Check
import Silmaril.Logic.ACL2.Standard.FixedLayout.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.FaultClassification

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.Status.FaultClassification
open Silmaril.Logic.ACL2.X86Run.WithStep

theorem trueList_equation (value : Object) :
    ofBool value.trueListp = eval Source.trueListFormals Source.trueList (by decide)
      (fun _ => value) := by
  change ofBool value.trueListp =
    if ofBool value.consp = nil then value.equal nil else ofBool value.cdr.trueListp
  cases value <;> rfl

theorem len_equation (value : Object) :
    value.len = eval Source.lenFormals Source.len (by decide) (fun _ => value) :=
  Object.len_source value

private theorem unsigned_eval (width value : Object) :
    eval Source.unsignedByteFormals Source.unsignedByte (by decide) ![width, value] =
      if ofBool width.integerp = nil then nil
      else if (width.less (integer 0)).logicalNot = nil then nil
      else AddIp.integerRange (integer 0) (AddIp.exptAtTwo (integer 2) width) value := rfl

theorem unsigned8_equation (value : Object) :
    ofBool (unsignedByteP 8 value) =
      eval Source.unsignedByteFormals Source.unsignedByte (by decide) ![integer 8, value] := by
  have width : ofBool (integer 8).integerp = truth := rfl
  have nonneg : ((integer 8).less (integer 0)).logicalNot = truth := by decide
  have bound : AddIp.exptAtTwo (integer 2) (integer 8) = integer (2 ^ 8) := by decide +kernel
  simp only [unsigned_eval, width, nonneg, truth_ne_nil, ite_false, bound,
    AddIp.integerRange_integerBounds, unsignedByteP]

theorem unsigned64_equation (value : Object) :
    ofBool (unsignedByteP 64 value) =
      eval Source.unsignedByteFormals Source.unsignedByte (by decide) ![integer 64, value] := by
  have width : ofBool (integer 64).integerp = truth := rfl
  have nonneg : ((integer 64).less (integer 0)).logicalNot = truth := by decide
  have bound : AddIp.exptAtTwo (integer 2) (integer 64) = integer (2 ^ 64) := by decide +kernel
  simp only [unsigned_eval, width, nonneg, truth_ne_nil, ite_false, bound,
    AddIp.integerRange_integerBounds, unsignedByteP]

theorem signed48_equation (value : Object) :
    ofBool (Environment.signedByteP 48 value) =
      AddIp.eval Source.signedByteFormals Source.signedByte (by decide) ![integer 48, value] :=
  AddIp.signedByte48_equation value

theorem page_equation (value : Object) :
    ofBool (page value) = eval Source.pageFormals Source.page (by decide) (fun _ => value) := by
  change ofBool (page value) =
    if ofBool value.trueListp = nil then nil
    else if value.len.equal (integer 3) = nil then nil
    else if ofBool (decide (value.car = pageTag)) = nil then nil
    else if ofBool (unsignedByteP 64 value.cdr.car) = nil then nil
    else ofBool (Environment.signedByteP 48 value.cdr.cdr.car)
  have length : value.len.equal (integer 3) = ofBool (decide (value.spineLength = 3)) :=
    FixedLayout.Source.len_equal value 3
  rw [length]
  simp only [FixedLayout.Source.testAnd, page]

theorem interrupt_equation (value : Object) :
    ofBool (interrupt value) = eval Source.interruptFormals Source.interrupt (by decide)
      (fun _ => value) := by
  change ofBool (interrupt value) =
    if ofBool value.trueListp = nil then nil
    else if value.len.equal (integer 2) = nil then nil
    else if ofBool (decide (value.car = interruptTag)) = nil then nil
    else ofBool (unsignedByteP 8 value.cdr.car)
  have length : value.len.equal (integer 2) = ofBool (decide (value.spineLength = 2)) :=
    FixedLayout.Source.len_equal value 2
  rw [length]
  simp only [FixedLayout.Source.testAnd, interrupt]

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.FaultClassification
