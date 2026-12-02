module

public import Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.FaultClassification

open Standard Object Translated WithStep

/-- The source only takes EXPT at base two and the natural exponents 8 and 64
in the checked unsigned-width calls. -/
def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.trueListName (fun x => ofBool x.trueListp),
   AppView.unary Source.lenName Object.len,
   AppView.binary Source.unsignedByteName (fun w x =>
     if w = integer w.natRank then ofBool (unsignedByteP w.natRank x) else nil),
   AppView.binary Source.signedByteName (fun w x =>
     if w = integer w.natRank then ofBool (Environment.signedByteP w.natRank x) else nil),
   (Source.integerRangeName, ⟨3, fun a => AddIp.integerRange (a 0) (a 1) (a 2)⟩),
   AppView.binary AddIp.Source.exptName AddIp.exptAtTwo,
   AppView.binary ⟨"ACL2", "BINARY-+"⟩ Object.binaryAdd,
   AppView.unary ⟨"COMMON-LISP", "CAR"⟩ Object.car,
   AppView.unary ⟨"COMMON-LISP", "CDR"⟩ Object.cdr,
   AppView.unary ⟨"COMMON-LISP", "CONSP"⟩ (fun x => ofBool x.consp),
   AppView.binary ⟨"COMMON-LISP", "EQ"⟩ Object.equal,
   AppView.binary ⟨"COMMON-LISP", "EQUAL"⟩ Object.equal,
   AppView.unary ⟨"COMMON-LISP", "INTEGERP"⟩ (fun x => ofBool x.integerp),
   AppView.binary ⟨"COMMON-LISP", "<"⟩ Object.less,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.Status.FaultClassification
