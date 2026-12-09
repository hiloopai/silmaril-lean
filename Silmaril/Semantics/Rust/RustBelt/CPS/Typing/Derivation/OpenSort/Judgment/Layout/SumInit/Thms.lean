module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.SumInit.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutSumInit

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ} {A : TraitContext Γ}
variable {types : List (Ty Γ)} {payload : Ty Γ}
local bi (IProp GF)

/-- Frozen [type_sum_unit_instr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L184-197).
The tag is the signed image of a checked variant index. The unit payload
occupies zero cells and the remaining cells stay as padding. -/
theorem SumVariant.unit_valid (variant : SumVariant types (.product .nil))
    (write : LayoutWrite E L (.sumOf types)) (dst : LayoutPath Γ)
    (fits : ∀ env : Env GF Γ, write.WidthMatches env) :
    (variant.unitInstruction write dst).Valid GF :=
  fun env => Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_sum_unit_at
    variant write dst env (fits env)

/-- Frozen [type_sum_assign_instr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L144-168).
The RHS is consumed at singleton ownership, which entails the payload's
one-cell size. This uses the whole sum's write accessor. -/
theorem SumVariant.assign_valid (variant : SumVariant types payload)
    (write : LayoutWrite E L (.sumOf types)) (dst rhs : LayoutPath Γ)
    (fits : ∀ env : Env GF Γ, write.WidthMatches env) :
    (variant.assignInstruction write dst rhs).Valid GF :=
  fun env => Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_sum_assign_at
    variant write dst rhs env (fits env)

/-- Frozen [type_sum_memcpy_instr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L213-248).
The copy length comes from the selected payload, transferred to offset
one. The whole-sum write close keeps the padding. The read close returns
its own post-context and restores its original lifetime and pool resources. -/
theorem SumVariant.memcpy_at (variant : SumVariant types payload)
    (write : LayoutWrite E L (.sumOf types)) (read : LayoutRead A E L payload)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ)
    (env : Env GF Γ) (fits : write.WidthMatches env) (traits : A.Satisfied env)
    (size : (payload.interp env).ty.size = width.interp env) :
    ⊢ (variant.memcpyInstruction write read dst width src).at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_sum_memcpy_at
    variant write read dst width src env fits traits size

theorem SumVariant.memcpy_valid (variant : SumVariant types payload)
    (write : LayoutWrite E L (.sumOf types)) (read : LayoutRead [] E L payload)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ)
    (fits : ∀ env : Env GF Γ, write.WidthMatches env)
    (size : ∀ env : Env GF Γ, (payload.interp env).ty.size = width.interp env) :
    (variant.memcpyInstruction write read dst width src).Valid GF :=
  fun env => variant.memcpy_at write read dst width src env (fits env)
    (fun _ _ member => nomatch member) (size env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
