module

public import Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs

open Standard Object Translated Status

def continuationName : Name := ⟨"ACL2", "C3-TRANSLATION-CONTINUATION"⟩

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"ACL2", "MEMBER-EQUAL"⟩ memberEqual,
   AppView.unary appViewName appView,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot,
   AppView.unary AppView.Source.endpName (fun x => ofBool (!x.consp)),
   AppView.unary ⟨"COMMON-LISP", "CAR"⟩ Object.car,
   AppView.unary ⟨"COMMON-LISP", "CDR"⟩ Object.cdr,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.binary Rip.Source.logextName Rip.logext]

def signature : Signature := (AppView.signatureOf operations).add continuationName 3

def interpretation (continuation : Translate) : Interpretation signature := fun {arity} fn args =>
  if h : fn.val = continuationName then
    have arityEq : 3 = arity := Option.some.inj (by simpa [signature, Signature.add, h] using fn.property)
    let atArity : Fin 3 → Object := fun index => args (index.cast arityEq)
    continuation (atArity 0) (atArity 1) (atArity 2)
  else
    AppView.interpretationOf operations
      ⟨fn.val, by simpa [signature, Signature.add, h] using fn.property⟩ args

def eval (continuation : Translate) (scope : List Name) (body : Raw)
    (h : (lower signature scope body).isSome = true) (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (interpretation continuation) args

end Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs
