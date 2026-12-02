module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Check
public import Silmaril.Logic.ACL2.Standard.BitSelection.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddIp

open Standard Translated Status Object

def integerRange (lower upper value : Object) : Object :=
  if ofBool value.integerp = nil then nil
  else if (value.less lower).logicalNot = nil then nil
  else value.less upper

def zip (value : Object) : Object :=
  if ofBool value.integerp = nil then truth else value.equal (integer 0)

/-- Only base 2 and natural exponents are used in the checked canonical-address path. -/
def exptAtTwo (base exponent : Object) : Object :=
  if base = integer 2 then BitSelection.Source.expt2 exponent else nil

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.canonicalName canonical,
   AppView.binary Source.segmentLimitName segmentLimit,
   AppView.binary Source.segmentLimitAName segmentLimit,
   AppView.binary Source.signedByteName (fun width value => ofBool (Environment.signedByteP width.natRank value)),
   (Source.integerRangeName, ⟨3, fun args => integerRange (args 0) (args 1) (args 2)⟩),
   AppView.binary Source.exptName exptAtTwo,
   AppView.unary Source.zipName zip,
   AppView.unary Source.fixName Object.fix,
   AppView.unary ⟨"COMMON-LISP", "INTEGERP"⟩ (fun x => ofBool x.integerp),
   AppView.unary ⟨"ACL2", "ACL2-NUMBERP"⟩ (fun x => ofBool x.numberp),
   AppView.unary ⟨"ACL2", "UNARY--"⟩ Object.unaryMinus,
   AppView.unary ⟨"ACL2", "UNARY-/"⟩ Object.reciprocal,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot,
   AppView.binary ⟨"COMMON-LISP", "<"⟩ Object.less,
   AppView.binary ⟨"ACL2", "BINARY-*"⟩ Object.binaryMul] ++ AddressSize.operations

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.AddIp
