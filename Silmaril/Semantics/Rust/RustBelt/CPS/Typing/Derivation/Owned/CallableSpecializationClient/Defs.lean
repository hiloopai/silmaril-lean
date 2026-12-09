module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient

open Lifetime

/-- The callback result mentions the outer ambient lifetime and its own
bound lifetime. The callback's argument is an owning pointer to self. -/
def callback {scope : Nat} (captured localRef : LifetimeRef (scope + 1)) : ScopedType scope :=
  .function 1 (.push .nil (.data (.owned 1 .self)))
    (.data (.product [.shared captured .integer, .shared localRef .integer]))

def source : RecursiveCallable 1 :=
  ⟨0, #v[], 2, .push .nil (callback (.bound 1) (.bound 2)),
    .data (.product [.shared (.bound 0) .self, .shared (.bound 1) .integer]), []⟩

def target : RecursiveCallable 1 :=
  ⟨1, #v[static], 1, .push .nil (callback (.bound 0) (.bound 2)),
    .data (.product [.shared (.bound 1) .self, .shared (.bound 1) .integer]),
    [(.bound 1, .bound 0)]⟩

/-- Select the target's new lifetime for the source's first position
and the target's captured lifetime for the source's second position. -/
def selection : LifetimeSubstitution 2 2 :=
  Fin.cases (.bound 1) (fun _ => .bound 0)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient
