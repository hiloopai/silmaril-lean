module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead

open Standard Object Translated Status

abbrev Addresses := Object → Object → Object → Object → Object

structure Bindings where
  translate : Translate
  addresses : Addresses
  physical : ReadPhysical

def translateName : Name := ⟨"X86ISA", "IA32E-LA-TO-PA"⟩
def addressesName : Name := ⟨"X86ISA", "LAS-TO-PAS"⟩
def physicalName : Name := ⟨"X86ISA", "READ-FROM-PHYSICAL-MEMORY"⟩

def operations : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩ AddIp.canonical,
   AppView.unary ⟨"ACL2", "ZP"⟩ Object.zp,
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ Object.mvNth]

def signature : Signature :=
  (((AppView.signatureOf operations).add translateName 3).add addressesName 4).add physicalName 2

def interpretation (bindings : Bindings) : Interpretation signature := fun {arity} fn args =>
  if ht : fn.val = translateName then
    have arityEq : 3 = arity := Option.some.inj (by
      simpa only [ht, show signature.arity translateName = some 3 by decide] using fn.property)
    let atArity : Fin 3 → Object := fun index => args (index.cast arityEq)
    bindings.translate (atArity 0) (atArity 1) (atArity 2)
  else if ha : fn.val = addressesName then
    have arityEq : 4 = arity := Option.some.inj (by
      simpa only [ha, show signature.arity addressesName = some 4 by decide] using fn.property)
    let atArity : Fin 4 → Object := fun index => args (index.cast arityEq)
    bindings.addresses (atArity 0) (atArity 1) (atArity 2) (atArity 3)
  else if hp : fn.val = physicalName then
    have arityEq : 2 = arity := Option.some.inj (by
      simpa only [hp, show signature.arity physicalName = some 2 by decide] using fn.property)
    let atArity : Fin 2 → Object := fun index => args (index.cast arityEq)
    bindings.physical (atArity 0) (atArity 1)
  else
    AppView.interpretationOf operations
      ⟨fn.val, by simpa [signature, Signature.add, ht, ha, hp] using fn.property⟩ args

def eval (bindings : Bindings) (scope : List Name) (body : Raw)
    (h : (lower signature scope body).isSome = true) (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (interpretation bindings) args

def zeroBinding : Addresses := fun _ _ _ state => noAddresses state

def evalAddresses (bindings : Bindings) (count address access state : Object) : Object :=
  eval bindings Source.lasFormals Source.las (by decide) ![count, address, access, state]

def evalSystem (bindings : Bindings) (count address access state : Object) : Object :=
  eval bindings Source.systemFormals Source.system (by decide) ![count, address, access, state]

def fromZero (translate : Translate) (readPhysical : ReadPhysical) : Bindings :=
  ⟨translate, zeroBinding, readPhysical⟩

end Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead
