module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Copy.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Iris Iris.BI Lifetime Borrow Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def sharedPairBody (κ : Lft) : RecursiveBody := .product [.boolean, .shared κ .self]

private theorem sharedPairGuard (κ : Lft) : (sharedPairBody κ).Guarded :=
  .product (.cons .boolean (.cons (.shared κ .self) .nil))

noncomputable def recursiveSharedPair (κ : Lft) : PackedType GF :=
  (sharedPairBody κ).fixed (sharedPairGuard κ)

theorem recursiveSharedPair_size (κ : Lft) : (recursiveSharedPair (GF := GF) κ).size = 2 :=
  fixed_width (sharedPairBody κ) (sharedPairGuard κ)

theorem recursiveSharedPair_copy (κ : Lft) : PackedCopy (recursiveSharedPair (GF := GF) κ) :=
  fixed_copy (sharedPairGuard κ) (.product (.cons .boolean (.cons (.shared κ .self) .nil)))

/-- Copy both cells of `μT. (bool, &shr{κ} T)` from a live shared source.
The generic read uses the recursive Copy accessor and closes it before
returning the original source reference. -/
theorem recursiveSharedPair_memcpy (E : ExternalCtx) (L : LocalCtx) (κ α : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L α) (dst src : Expr) :
    let ty := recursiveSharedPair (GF := GF) κ;
    ⊢ typedInstruction E L
      [.hasty dst (boxOwnership 2 (uninitOwnership 2)), .hasty src (sharedRef α ty).own]
      (memcpyExpr dst (.lit (.int 2)) src)
      (fun _ => [.hasty dst (boxOwnership 2 ty.own), .hasty src (sharedRef α ty).own]) := by
  have sized : OwnershipHasSize (recursiveSharedPair (GF := GF) κ).own 2 :=
    recursiveSharedPair_size (GF := GF) κ ▸ owned_size (recursiveSharedPair (GF := GF) κ)
  exact type_memcpy_instr E L 2 _ _ _ _ _ sized
    (write_box E L 2 _ _ (uninit_ownership_has_size 2) sized)
    (read_shr E L α _ (recursiveSharedPair_copy κ) alive) 2 rfl dst src

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
