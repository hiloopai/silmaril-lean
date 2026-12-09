module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize

open Standard Translated Status Object

def operations : List (Name × AppView.Operation) :=
  [AppView.binary Source.segmentAttributeName segmentAttribute,
   AppView.binary Source.segmentAttributeAName segmentAttribute,
   (AppView.Source.xrName, ⟨3, fun args => persistentRead (args 0) (args 1) (args 2)⟩),
   AppView.unary Source.descriptorDName descriptorD,
   AppView.unary Source.descriptorFixName (loghead (integer 16)),
   (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩,
     ⟨3, fun args => (args 0).partSelectWidthLow (args 1) (args 2)⟩),
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.binary ⟨"COMMON-LISP", "EQL"⟩ Object.eql,
   AppView.binary Source.numericEqualName Object.equal]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize
