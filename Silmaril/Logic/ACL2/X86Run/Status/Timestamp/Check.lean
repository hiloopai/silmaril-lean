module

public import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Source
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Timestamp

open Standard Translated Object

/-- Specialization of the record writer to the checked timestamp key. -/
def selectedFix (key value : Object) : Object :=
  if key = field then value.nfix else value

def counterOperations : List (Name × AppView.Operation) :=
  [AppView.unary Source.readName read,
   AppView.unary Source.readAName read,
   AppView.binary Source.writeName write,
   AppView.binary Source.writeAName write,
   AppView.unary Source.narrowName narrow,
   AppView.unary Source.nfixName Object.nfix,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.binary ⟨"COMMON-LISP", "<"⟩ Object.less,
   AppView.unary ⟨"COMMON-LISP", "INTEGERP"⟩ (fun x => ofBool x.integerp)]

def operations : List (Name × AppView.Operation) :=
  counterOperations ++ InhibitWriter.operations selectedFix

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.Status.Timestamp
