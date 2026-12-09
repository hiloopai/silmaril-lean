module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Equivalence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample

open Lifetime

def withUnit : RecursiveBody := .unique static (.product [.unit, .self])

def withoutUnit : RecursiveBody := .unique static .self

theorem withUnitGuard : withUnit.Guarded := .unique ..

theorem withoutUnitGuard : withoutUnit.Guarded := .unique ..

/-- The nested callable borrows at the enclosing binder's index. Its own
lifetime binder extends that scope, and its argument is recursive self. -/
def callback (pointee : RecursiveBody (OwnedDerivation.LifetimeRef 2)) : ScopedType 1 :=
  .function 1 (.push .nil (.data .self)) (.data (.unique (.bound 0) pointee))

def withUnitInputs : ScopedArguments 1 1 := .push .nil (callback (.product [.unit, .self]))

def withoutUnitInputs : ScopedArguments 1 1 := .push .nil (callback .self)

def result : ScopedType 1 := .data (.unique (.bound 0) .self)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample
