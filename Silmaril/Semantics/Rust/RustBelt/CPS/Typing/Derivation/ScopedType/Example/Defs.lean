module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example

open Iris Lifetime Packed

/-- The inner callable receives references to the open type at the
enclosing lifetime and at its own newly bound lifetime, in that order. -/
def innerArgs : ScopedArguments 2 2 :=
  .push (.push .nil (.data (.shared (.bound 0) .self))) (.data (.shared (.bound 1) .self))

def inner : ScopedType 1 :=
  .function 1 innerArgs (.data .self) [(.bound 1, .bound 0)]

def outerArgs : ScopedArguments 1 1 := .push .nil inner

variable {GF : BundledGFunctors} [TypeG GF]

/-- A recursive callable returns itself as a type and takes a callback
that uses both its enclosing lifetime and its own lifetime. -/
noncomputable def recursiveCallable : PackedType GF :=
  fixedFunction #v[] 1 outerArgs (.data .self) []

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example
