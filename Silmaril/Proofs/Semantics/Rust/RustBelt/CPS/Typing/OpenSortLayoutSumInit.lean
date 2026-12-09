module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.SumInit.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Packed

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ} {A : TraitContext Γ}
variable {types : List (Ty Γ)} {payload : Ty Γ}
local bi (IProp GF)

private theorem variant_interp (variant : SumVariant types payload) (env : Env GF Γ) :
    (types.map fun ty => (ty.interp env).ty)[variant.tag]? = some (payload.interp env).ty := by
  rw [List.getElem?_map, variant.lookup]
  rfl

theorem layout_sum_unit_at (variant : SumVariant types (.product .nil))
    (write : LayoutWrite E L (.sumOf types)) (dst : LayoutPath Γ)
    (env : Env GF Γ) (fits : write.WidthMatches env) :
    ⊢ (variant.unitInstruction write dst).at env := by
  obtain ⟨dstIn, dstOut, dstInAt, dstOutAt, access⟩ := write.access_at env fits
  rw [Ty.sumOf_interp] at access
  simp only [SumVariant.unitInstruction, LayoutInstructionJudgment.at, LayoutResources.interp,
    LayoutCode.interp, List.map_cons, List.map_nil, LayoutResource.interp_subst,
    Substitution.environment_weakenVal, dstInAt, dstOutAt]
  exact
      type_sum_unit_instr _ _ variant.tag _ dstIn dstOut (dst.interp env) (variant_interp variant env) access

theorem layout_sum_assign_at (variant : SumVariant types payload)
    (write : LayoutWrite E L (.sumOf types)) (dst rhs : LayoutPath Γ)
    (env : Env GF Γ) (fits : write.WidthMatches env) :
    ⊢ (variant.assignInstruction write dst rhs).at env := by
  obtain ⟨dstIn, dstOut, dstInAt, dstOutAt, access⟩ := write.access_at env fits
  rw [Ty.sumOf_interp] at access
  simp only [SumVariant.assignInstruction, LayoutInstructionJudgment.at, LayoutResources.interp,
    LayoutCode.interp, List.map_cons, List.map_nil, LayoutResource.interp_subst,
    Substitution.environment_weakenVal, dstInAt, dstOutAt]
  exact
      type_sum_assign_instr _ _ variant.tag _ _ dstIn dstOut (dst.interp env) (rhs.interp env)
        (variant_interp variant env) access

theorem layout_sum_memcpy_at (variant : SumVariant types payload)
    (write : LayoutWrite E L (.sumOf types)) (read : LayoutRead A E L payload)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ)
    (env : Env GF Γ) (fits : write.WidthMatches env) (traits : A.Satisfied env)
    (size : (payload.interp env).ty.size = width.interp env) :
    ⊢ (variant.memcpyInstruction write read dst width src).at env := by
  obtain ⟨dstIn, dstOut, dstInAt, dstOutAt, writeAccess⟩ := write.access_at env fits
  obtain ⟨srcIn, srcOut, srcInAt, srcOutAt, readAccess⟩ := read.access_at env traits
  rw [Ty.sumOf_interp] at writeAccess
  simp only [SumVariant.memcpyInstruction, LayoutInstructionJudgment.at, LayoutResources.interp,
    LayoutCode.interp, List.map_cons, List.map_nil, LayoutResource.interp_subst,
    Substitution.environment_weakenVal, dstInAt, dstOutAt, srcInAt, srcOutAt, ← size]
  exact
      type_sum_memcpy_instr _ _ variant.tag _ _ dstIn dstOut srcIn srcOut (dst.interp env) (src.interp env)
        (variant_interp variant env) writeAccess readAccess

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
