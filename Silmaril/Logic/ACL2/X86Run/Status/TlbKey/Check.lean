module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbKey

open Standard Translated Object

def Fields.ofArguments (args : Fin 9 → Object) : Fields :=
  ⟨args 0, args 1, args 2, args 3, args 4, args 5, args 6, args 7, args 8⟩

def operations : List (Name × AppView.Operation) :=
  [(⟨"X86ISA", "TLB-KEY"⟩, ⟨9, fun args => construct (Fields.ofArguments args)⟩),
   AppView.unary ⟨"ACL2", "BFIX$INLINE"⟩ bitFix,
   AppView.unary ⟨"X86ISA", "2BITS-FIX"⟩ (loghead (integer 2)),
   AppView.unary ⟨"X86ISA", "36BITS-FIX"⟩ (loghead (integer 36)),
   (⟨"ACL2", "LOGAPP"⟩, ⟨3, fun args => Rip.logapp (args 0) (args 1) (args 2)⟩),
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   AppView.binary ⟨"COMMON-LISP", "EQL"⟩ eql]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.Status.TlbKey
