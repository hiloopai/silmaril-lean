module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient

open Lifetime

def short : Lft := {1}

def dataBody (κ : Lft) : RecursiveBody :=
  .product [.unit, .sum [.integer, .owned 1 (.shared κ .self)]]

theorem dataGuard (κ : Lft) : (dataBody κ).Guarded :=
  .product (.cons .unit (.cons (.sum (.cons .integer (.cons (.owned ..) .nil))) .nil))

/-- The callback argument's own input is contravariant twice in the
outer contract. Its shared result mentions the outer lifetime binder. -/
def callback : ScopedType 1 :=
  .function 1 (.push .nil (.data (.owned 1 .self)))
    (.data (.shared (.bound 0) .integer))

def inputs : ScopedArguments 1 1 := .push .nil callback

def sourceResult : ScopedType 1 := .data (.shared (.fixed static) .self)

def targetResult : ScopedType 1 := .data (.shared (.bound 0) .self)

def targetEdges : List (LifetimeRef 1 × LifetimeRef 1) := [(.bound 0, .fixed static)]

def sourceSignature : RecursiveCallable 1 := ⟨0, #v[], 1, inputs, sourceResult, []⟩

def targetSignature : RecursiveCallable 1 := ⟨0, #v[], 1, inputs, targetResult, targetEdges⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient
