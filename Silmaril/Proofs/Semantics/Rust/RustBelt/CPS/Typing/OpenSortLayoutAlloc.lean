module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Borrow

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem layout_new_at (E : Edges Γ) (L : LocalLifetimes Γ) (width : LayoutWidth Γ) (env : Env GF Γ) :
    ⊢ (newInstruction E L width).at env := by
  let n := width.interp env
  have checked := type_new_instr (GF := GF) (E.interp env) (L.interp env) (n : Int) (Int.natCast_nonneg n)
  change ⊢ typedInstruction _ _ [] (newExpr (n : Int))
    (fun v => [.hasty v.toExpr (ownPtrOwnership
      ((width.subst Substitution.weakenVal).interp (env.extend (s := .val) v))
      ((width.subst Substitution.weakenVal).interp (env.extend (s := .val) v))
      (uninitOwnership ((width.subst Substitution.weakenVal).interp (env.extend (s := .val) v))))])
  simp only [LayoutWidth.interp_subst, Substitution.environment_weakenVal, own_ptr_box]
  exact checked

private theorem layout_contents_size (env : Env GF Γ) (contents : LayoutContents Γ) :
    OwnershipHasSize (contents.interp env).2 (contents.interp env).1 := by
  cases contents with
  | typed ty => exact Packed.owned_size (ty.interp env).ty
  | uninit width => exact uninit_ownership_has_size (width.interp env)

theorem layout_delete_at (E : Edges Γ) (L : LocalLifetimes Γ) (addr : LayoutPath Γ)
    (width allocation : LayoutWidth Γ) (contents : LayoutContents Γ) (env : Env GF Γ)
    (sizes : DeleteWidths env width allocation contents) :
    ⊢ (deleteInstruction E L addr width allocation contents).at env := by
  obtain ⟨denominator, size⟩ := sizes
  change ⊢ typedInstruction _ _ [.hasty (addr.interp env) (ownPtrOwnership (allocation.interp env)
    (contents.interp env).1 (contents.interp env).2)] (deleteExpr (width.interp env : Int) (addr.interp env))
    (fun _ => [])
  rw [denominator, ← size, own_ptr_box]
  exact type_delete_instr _ _ _ _ (layout_contents_size env contents) (addr.interp env)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
