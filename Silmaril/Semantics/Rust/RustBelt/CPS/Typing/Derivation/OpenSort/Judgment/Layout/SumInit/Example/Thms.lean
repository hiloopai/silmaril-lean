module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.SumInit.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.SumInit.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutSumInitExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutSumInitExample

open Iris Iris.BI Borrow Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Initialize tag 1 by moving a multi-cell payload, including a linear
box, into uninitialized storage. The existing continuation receives the
sum, the emptied source, the destination prefix, and the unrelated frame. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutSumInitExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (width : Nat) : ⊢ program.at (atWidth env width) :=
  program_valid.instantiate (atWidth env width)

/-- The widths of the sum, payload, and padding, followed by the tag's
offset and the destination allocation denominator. -/
theorem init_layouts (env : Env GF Ambient) :
    initLayout (atWidth env 2) = (7, 3, 3, 2, 9) ∧
    initLayout (atWidth env 4) = (7, 5, 1, 4, 11) :=
  ⟨rfl, rfl⟩

theorem continuation_post (env : Env GF Scope) :
    let sum := (sumType.interp env).ty
    let n := payloadWidth.interp env
    (receiverContract.interp env).inputs #v[] =
      .hasty (destination.interp env) (ownPtrOwnership (dstAllocation.interp env) sum.size sum.own) ::
      .hasty (source.interp env) (ownPtrOwnership n n (uninitOwnership n)) ::
      frame.interp env :=
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutSumInitExample
