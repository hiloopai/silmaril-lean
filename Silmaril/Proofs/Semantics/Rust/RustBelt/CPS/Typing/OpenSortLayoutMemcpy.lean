module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Memcpy.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Packed

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {A : TraitContext Γ} {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}
local bi (IProp GF)

theorem layout_memcpy_at (write : LayoutWrite E L ty) (read : LayoutRead A E L ty)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ) (env : Env GF Γ)
    (fits : write.WidthMatches env) (traits : A.Satisfied env)
    (size : (ty.interp env).ty.size = width.interp env) :
    ⊢ (memcpyInstruction write read dst width src).at env := by
  obtain ⟨dstIn, dstOut, dstInAt, dstOutAt, writeAccess⟩ := write.access_at env fits
  obtain ⟨srcIn, srcOut, srcInAt, srcOutAt, readAccess⟩ := read.access_at env traits
  let payload := (ty.interp env).ty
  have returned (result : Value) :
      (memcpyInstruction write read dst width src).output.interp (env.extend (s := .val) result) =
        [TypeCtxEntry.hasty (dst.interp env) dstOut, TypeCtxEntry.hasty (src.interp env) srcOut] := by
    simp only [memcpyInstruction, LayoutResources.interp, List.map_cons, List.map_nil,
      LayoutResource.interp_subst, Substitution.environment_weakenVal, dstOutAt, srcOutAt]
  change ⊢ typedInstruction (E.interp env) (L.interp env)
    [(write.input dst).interp env, (read.input src).interp env]
    (memcpyExpr (dst.interp env) (.lit (.int (width.interp env : Int))) (src.interp env))
    (fun result => (memcpyInstruction write read dst width src).output.interp (env.extend (s := .val) result))
  simp only [dstInAt, srcInAt, returned]
  exact type_memcpy_instr _ _ payload.size payload.own dstIn dstOut srcIn srcOut
    (Packed.owned_size payload) writeAccess readAccess _ (congrArg Int.ofNat size) _ _

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
