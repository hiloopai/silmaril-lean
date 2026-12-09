module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris

/-- The exact ordered ownership entries supplied by separately typed values. -/
def valueImportCtx {GF : BundledGFunctors} (imports : List (Value × Ownership GF)) : TypeCtx GF :=
  imports.map fun (value, own) => .hasty value.toExpr own

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
