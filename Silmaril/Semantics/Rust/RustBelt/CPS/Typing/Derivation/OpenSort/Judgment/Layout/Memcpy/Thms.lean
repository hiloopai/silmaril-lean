module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutMemcpy

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {A : TraitContext Γ} {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}
local bi (IProp GF)

/-- Open [S-memcpy](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=13)
via frozen [type_memcpy_instr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L269-281).
The width operand agrees with the shared read/write type at the same
valuation. Spatial ownership supplies the separated source and
destination vectors. Both accessors return their exact post-states. -/
theorem layout_memcpy_at (write : LayoutWrite E L ty) (read : LayoutRead A E L ty)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ) (env : Env GF Γ)
    (fits : write.WidthMatches env) (traits : A.Satisfied env)
    (size : (ty.interp env).ty.size = width.interp env) :
    ⊢ (memcpyInstruction write read dst width src).at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_memcpy_at write read dst width src env fits traits size

/-- Uniform S-memcpy when the read relies on structural traits alone. -/
theorem layout_memcpy (write : LayoutWrite E L ty) (read : LayoutRead [] E L ty)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ)
    (fits : ∀ env : Env GF Γ, write.WidthMatches env)
    (size : ∀ env : Env GF Γ, (ty.interp env).ty.size = width.interp env) :
    (memcpyInstruction write read dst width src).Valid GF :=
  fun env => layout_memcpy_at write read dst width src env (fits env)
    (fun _ _ member => nomatch member) (size env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
