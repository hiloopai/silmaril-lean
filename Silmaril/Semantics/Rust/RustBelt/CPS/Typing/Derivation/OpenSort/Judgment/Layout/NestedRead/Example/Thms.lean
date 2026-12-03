module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.NestedRead.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.NestedRead.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutNestedReadExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutNestedReadExample

open Iris Iris.BI Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Load the inner unique pointer from the layout path, then load its
owning pointer. The continuation receives the final view and the frame. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutNestedReadExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (n : Nat) : ⊢ program.at (atWidth env n) :=
  program_valid.instantiate (atWidth env n)

/-- Pointer cell offset, inner allocation denominator, and payload width. -/
theorem pointer_layouts (env : Env GF Ambient) :
    pointerLayout (atWidth env 2) = (2, 5, 3) ∧ pointerLayout (atWidth env 5) = (5, 8, 6) :=
  ⟨rfl, rfl⟩

theorem continuation_post (env : Env GF Scope) (result : Value) :
    (receiver.interp env).inputs #v[result] =
      .hasty result.toExpr (uniqOwnership (env.resolveLft outer) (payload.interp env).own) ::
        frame.interp env :=
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutNestedReadExample
