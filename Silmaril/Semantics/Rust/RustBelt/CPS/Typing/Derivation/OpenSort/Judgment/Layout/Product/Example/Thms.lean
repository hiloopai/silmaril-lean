module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutProductExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutProductExample

open Iris Iris.BI Borrow

variable {GF : BundledGFunctors} [TypeG GF]

/-- Split the input product, read its integer field, and pass the result,
recombined owner, and unrelated frame to an existing continuation. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutProductExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (n : Nat) : ⊢ program.at (atWidth env n) :=
  program_valid.instantiate (atWidth env n)

/-- The unit and shared-reference offsets coincide. The denominator still
accounts for the suffix box and all other cells. -/
theorem field_layouts (env : Env GF Ambient) :
    fieldLayout (atWidth env 2) = (2, 2, 4) ∧ fieldLayout (atWidth env 5) = (5, 5, 7) :=
  ⟨rfl, rfl⟩

theorem continuation_post (env : Env GF Scope) (result : Value) :
    let contents := (LayoutType.product fields).interp env
    (receiver.interp env).inputs #v[result] =
      .hasty (productPath.interp env) (ownPtrOwnership (allocation.interp env) contents.size contents.own) ::
      .hasty result.toExpr (fieldType.interp env).ty.own :: frame.interp env :=
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutProductExample
