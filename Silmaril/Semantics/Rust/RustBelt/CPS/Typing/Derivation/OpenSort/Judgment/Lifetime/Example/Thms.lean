module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLifetimeExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LifetimeExample

open Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- The read uses the short unique loan and binds the actual loaded integer.
The jump after Endlft transfers that integer, the recovered box, and the
untouched caller box at the outer local lifetime context. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LifetimeExample.program_valid

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LifetimeExample
