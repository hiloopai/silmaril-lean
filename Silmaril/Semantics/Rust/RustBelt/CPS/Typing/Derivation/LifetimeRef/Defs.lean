module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Lifetime

/-- A lifetime in a signature is fixed or names one of its bound indices. -/
inductive LifetimeRef (m : Nat) where
  | fixed (lifetime : Lft)
  | bound (index : Fin m)

def LifetimeRef.resolve {m : Nat} (selected : Vector Lft m) : LifetimeRef m → Lft
  | .fixed κ => κ
  | .bound i => selected[i]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
