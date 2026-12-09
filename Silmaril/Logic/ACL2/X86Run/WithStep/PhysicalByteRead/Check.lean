module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

open Standard Object Translated Status

abbrev Read := Object → Object → Object

def foldName : Name := ⟨"X86ISA", "READ-FROM-PHYSICAL-MEMORY"⟩

def operations : List (Name × AppView.Operation) :=
  [AppView.unary AppView.Source.endpName (fun x => ofBool (!x.consp)),
   AppView.unary ⟨"COMMON-LISP", "CAR"⟩ Object.car,
   AppView.unary ⟨"COMMON-LISP", "CDR"⟩ Object.cdr,
   AppView.binary ⟨"X86ISA", "MEMI"⟩ PeripheralClock.readByte,
   AppView.binary ⟨"COMMON-LISP", "ASH"⟩ Object.ash,
   AppView.binary ⟨"ACL2", "BINARY-LOGIOR"⟩ Object.binaryLogior]

def signature : Signature := (AppView.signatureOf operations).add foldName 2

def interpretation (recur : Read) : Interpretation signature := fun {arity} fn args =>
  if h : fn.val = foldName then
    have arityEq : 2 = arity := Option.some.inj (by simpa [signature, Signature.add, h] using fn.property)
    let atArity : Fin 2 → Object := fun index => args (index.cast arityEq)
    recur (atArity 0) (atArity 1)
  else
    AppView.interpretationOf operations
      ⟨fn.val, by simpa [signature, Signature.add, h] using fn.property⟩ args

def evalFold (recur : Read) (addresses state : Object) : Object :=
  let body : Checked signature Source.foldFormals Source.fold :=
    (lower signature Source.foldFormals Source.fold).get (by decide)
  body.eval (scope := Source.foldFormals) (interpretation recur) ![addresses, state]

/-- One cons step and its terminal source evaluation cover the reachable singleton call. -/
def evalAtMostOne : Read := evalFold (evalFold (fun _ _ => integer 0))

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead
