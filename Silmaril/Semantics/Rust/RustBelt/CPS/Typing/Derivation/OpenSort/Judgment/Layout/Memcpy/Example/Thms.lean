module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Memcpy.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Memcpy.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutMemcpyExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutMemcpyExample

open Iris Iris.BI Borrow Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Move the multi-cell product containing a linear box and jump to the
existing continuation with both post-states and the original frame. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutMemcpyExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (width : Nat) : ⊢ program.at (atWidth env width) :=
  program_valid.instantiate (atWidth env width)

/-- The copy length, destination and source offsets, and the two
allocation denominators at different valuations of the outer type. -/
theorem copy_layouts (env : Env GF Ambient) :
    copyLayout (atWidth env 2) = (3, 2, 1, 5, 4) ∧
    copyLayout (atWidth env 4) = (5, 4, 1, 9, 6) :=
  ⟨rfl, rfl⟩

/-- The continuation gets the product at the destination and uninitialized
storage at the source, with both allocation denominators and the frame. -/
theorem continuation_post (env : Env GF Scope) :
    let ty := (payload.interp env).ty
    (receiverContract.interp env).inputs #v[] =
      .hasty (destination.interp env) (ownPtrOwnership (dstAllocation.interp env) ty.size ty.own) ::
      .hasty (source.interp env) (ownPtrOwnership (srcAllocation.interp env) ty.size (uninitOwnership ty.size)) ::
      frame.interp env :=
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutMemcpyExample
