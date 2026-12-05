module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead

open Standard Object Translated Status

abbrev Read := Object → Object → Object → Object → Object

def rb1Name : Name := ⟨"X86ISA", "RB-1"⟩

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"X86ISA", "RVM08$INLINE"⟩ rvm,
   AppView.binary ⟨"X86ISA", "MEMI"⟩ PeripheralClock.readByte,
   AppView.unary ⟨"X86ISA", "N48$INLINE"⟩ n48,
   AppView.unary ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩ AddIp.canonical,
   AppView.unary appViewName appView,
   AppView.unary ⟨"ACL2", "ZP"⟩ Object.zp,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ Object.mvNth,
   AppView.binary ⟨"ACL2", "BINARY-LOGIOR"⟩ Object.binaryLogior,
   AppView.binary ⟨"COMMON-LISP", "ASH"⟩ Object.ash]

def signature : Signature := (AppView.signatureOf operations).add rb1Name 4

def interpretation (rb1 : Read) : Interpretation signature := fun {arity} fn args =>
  if h : fn.val = rb1Name then
    have exactArity : 4 = arity := Option.some.inj (by simpa [signature, Signature.add, h] using fn.property)
    let atArity : Fin 4 → Object := fun i => args (i.cast exactArity)
    rb1 (atArity 0) (atArity 1) (atArity 2) (atArity 3)
  else
    AppView.interpretationOf operations
      ⟨fn.val, by simpa [signature, Signature.add, h] using fn.property⟩ args

def eval (rb1 : Read) (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (interpretation rb1) args

def zeroBinding : Read := fun _ _ _ state => emptyRead state

def evalRb1 (recur : Read) : Read :=
  fun count address access state => eval recur Source.rb1Formals Source.rb1 (by decide)
    ![count, address, access, state]

def evalRbOne (address access state system : Object) : Object :=
  eval (evalRb1 zeroBinding) Source.rbFormals Source.rb (by decide)
    ![integer 1, address, access, state, system]

end Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead
