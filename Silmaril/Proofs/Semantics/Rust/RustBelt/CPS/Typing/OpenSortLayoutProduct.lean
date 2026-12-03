module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Defs

import Mathlib.Data.List.Perm.Basic
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Operational (Location)
open Iris Iris.BI Packed

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

mutual
  theorem layout_type_width (ty : LayoutType Γ) (env : Env GF Γ) :
      ty.width.interp env = (ty.interp env).size := by
    cases ty with
    | plain | owned | unique | shared => rfl
    | product fields => exact (layout_types_width fields env).trans (packed_product_size _).symm
  termination_by structural ty

  private theorem layout_types_width (fields : LayoutTypes Γ) (env : Env GF Γ) :
      fields.width.interp env = ((fields.interp env).map PackedType.size).sum := by
    cases fields with
    | nil => rfl
    | cons ty fields =>
      simp only [LayoutTypes.width, LayoutWidth.interp, LayoutTypes.interp, List.map_cons, List.sum_cons,
        layout_type_width ty env, layout_types_width fields env]
  termination_by structural fields
end

private noncomputable def fieldPointer (mode : LayoutProductMode Γ) (env : Env GF Γ) :
    PackedType GF → Ownership GF :=
  match mode with
  | .owned allocation => ownProductPointer (allocation.interp env)
  | .unique κ => uniqueProductPointer (env.resolveLft κ)
  | .shared κ => sharedProductPointer (env.resolveLft κ)

private theorem pointer_interp (mode : LayoutProductMode Γ) (ty : LayoutType Γ) (env : Env GF Γ) :
    ((mode.pointer ty).interp env).own = fieldPointer mode env (ty.interp env) := by
  cases mode <;> rfl

private theorem fields_from_interp (mode : LayoutProductMode Γ) (base : Path Γ)
    (fields : LayoutTypes Γ) (offset : LayoutWidth Γ) (env : Env GF Γ) :
    (mode.fieldsFrom base fields offset).interp env =
      hastyPtrOffsets (base.interp env) (fieldPointer mode env) (fields.interp env) (offset.interp env) := by
  cases fields with
  | nil => rfl
  | cons ty fields =>
    simp only [LayoutProductMode.fieldsFrom, LayoutTypes.places, LayoutResources.interp, List.map_cons,
      LayoutResource.interp, LayoutTypes.interp, pointer_interp, hastyPtrOffsets]
    change _ :: (mode.fieldsFrom base fields (.add offset ty.width)).interp env = _
    rw [fields_from_interp mode base fields, LayoutWidth.interp, layout_type_width]
    rfl
termination_by structural fields

/-- Flattening the two layout offsets agrees even when the base path
fails to evaluate to a location. -/
private theorem offset_add_eval (base : Expr) (start off : Nat) :
    evalPath (productOffsetPath (productOffsetPath base start) off) =
      evalPath (productOffsetPath base (start + off)) := by
  simp only [productOffsetPath, evalPath]
  cases eval : evalPath base with
  | none => rfl
  | some v =>
    cases v with
    | recursive => rfl
    | lit literal =>
      cases literal <;> simp [Location.shift, Int.add_assoc]

private theorem offsets_add (tid : NaInvPoolName) (base : Expr) (start off : Nat)
    (ptr : PackedType GF → Ownership GF) (types : List (PackedType GF)) :
    typeCtx tid (hastyPtrOffsets (productOffsetPath base start) ptr types off) =
      typeCtx tid (hastyPtrOffsets base ptr types (start + off)) := by
  induction types generalizing off with
  | nil => rfl
  | cons ty types ih =>
    simp only [hastyPtrOffsets, typeCtx, typeCtxEntry, offset_add_eval, Nat.add_assoc, ih]

private theorem fields_interp (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (env : Env GF Γ) (tid : NaInvPoolName) :
    typeCtx tid ((mode.fields base fields).interp env) =
      typeCtx tid (hastyPtrOffsets (base.interp env) (fieldPointer mode env) (fields.interp env) 0) := by
  rcases base with ⟨base, offset⟩
  cases offset with
  | none => exact congrArg (typeCtx tid) (fields_from_interp mode base fields (.cells 0) env)
  | some offset =>
    change typeCtx tid ((mode.fieldsFrom base fields offset).interp env) =
      typeCtx tid (hastyPtrOffsets (productOffsetPath (base.interp env) (offset.interp env))
        (fieldPointer mode env) (fields.interp env) 0)
    rw [fields_from_interp, offsets_add, Nat.add_zero]

private theorem split_semantic (E : ExternalCtx) (L : LocalCtx) (base : Expr)
    (fields : List (PackedType GF)) (mode : LayoutProductMode Γ) (env : Env GF Γ) :
    TypeCtxIncl E L [.hasty base (fieldPointer mode env (packedProduct fields))]
      (hastyPtrOffsets base (fieldPointer mode env) fields 0) := by
  cases mode with
  | owned allocation => exact tctx_split_own_prod E L base (allocation.interp env) fields
  | unique κ => exact tctx_split_uniq_prod E L base (env.resolveLft κ) fields
  | shared κ => exact tctx_split_shr_prod E L base (env.resolveLft κ) fields

private theorem merge_semantic (E : ExternalCtx) (L : LocalCtx) (base : Expr)
    (fields : List (PackedType GF)) (mode : LayoutProductMode Γ) (env : Env GF Γ)
    (nonempty : fields ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets base (fieldPointer mode env) fields 0)
      [.hasty base (fieldPointer mode env (packedProduct fields))] := by
  cases mode with
  | owned allocation => exact tctx_merge_own_prod E L base (allocation.interp env) fields nonempty
  | unique κ => exact tctx_merge_uniq_prod E L base (env.resolveLft κ) fields nonempty
  | shared κ => exact tctx_merge_shr_prod E L base (env.resolveLft κ) fields nonempty

theorem layout_product_split (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (E : Edges Γ) (L : LocalLifetimes Γ) (env : Env GF Γ) :
    TypeCtxIncl (E.interp env) (L.interp env) (LayoutResources.interp env [mode.whole base fields])
      ((mode.fields base fields).interp env) := by
  intro tid q
  rw [fields_interp]
  simpa only [LayoutResources.interp, List.map_cons, List.map_nil, LayoutProductMode.whole,
    LayoutResource.interp, pointer_interp, LayoutType.interp] using
    split_semantic (E.interp env) (L.interp env) (base.interp env) (fields.interp env) mode env tid q

theorem layout_product_merge (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (E : Edges Γ) (L : LocalLifetimes Γ) (env : Env GF Γ)
    (nonempty : fields.Nonempty) :
    TypeCtxIncl (E.interp env) (L.interp env) ((mode.fields base fields).interp env)
      (LayoutResources.interp env [mode.whole base fields]) := by
  have someField : fields.interp env ≠ [] := by cases fields <;> simp_all [LayoutTypes.Nonempty, LayoutTypes.interp]
  intro tid q
  rw [fields_interp]
  simpa only [LayoutResources.interp, List.map_cons, List.map_nil, LayoutProductMode.whole,
    LayoutResource.interp, pointer_interp, LayoutType.interp] using
    merge_semantic (E.interp env) (L.interp env) (base.interp env) (fields.interp env) mode env someField tid q

theorem layout_product_extract (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (E : Edges Γ) (L : LocalLifetimes Γ) (env : Env GF Γ)
    (index : Fin (mode.fields base fields).length) (frame : LayoutResources Γ) :
    TypeCtxExtractCtx (E.interp env) (L.interp env)
      (LayoutResources.interp env [(mode.fields base fields)[index.val]]) (LayoutResources.interp env (mode.whole base fields :: frame))
      (LayoutResources.interp env ((mode.fields base fields).eraseIdx index.val ++ frame)) := by
  have select := (List.getElem_cons_eraseIdx_perm index.isLt).symm.append_right frame
  apply tctx_incl_trans _ _ (tctx_incl_frame_r _ _ (frame.interp env) (layout_product_split mode base fields E L env))
  apply tctx_incl_perm
  simpa only [LayoutResources.interp, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
    select.map (LayoutResource.interp env)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
