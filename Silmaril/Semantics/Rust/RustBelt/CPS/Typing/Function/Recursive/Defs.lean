module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris

/-- The function body gets the callable entry at a named self binder. -/
noncomputable def functionSelfInputs {GF : BundledGFunctors} [TypeG GF] {A : Type} {n : Nat}
    (self : Binder) (fp : A → FunctionParams GF n) (f : Value) : TypeCtx GF :=
  match self with
  | .anon => []
  | .named _ => [.hasty f.toExpr (functionOwnership fp)]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
