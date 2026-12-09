module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutAlloc

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [type_new_instr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L248-258).
Positive widths allocate fresh poison-filled cells. At width zero the
frozen closure returns its designated location without allocating cells. -/
theorem layout_new (E : Edges Γ) (L : LocalLifetimes Γ) (width : LayoutWidth Γ) :
    (newInstruction E L width).Valid GF :=
  fun env => Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_new_at E L width env

/-- Frozen [type_delete_instr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L282-293).
The input has the full owner at the operand width. The instruction
returns an empty post-context. -/
theorem layout_delete_at (E : Edges Γ) (L : LocalLifetimes Γ) (addr : LayoutPath Γ)
    (width allocation : LayoutWidth Γ) (contents : LayoutContents Γ) (env : Env GF Γ)
    (sizes : DeleteWidths env width allocation contents) :
    ⊢ (deleteInstruction E L addr width allocation contents).at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_delete_at E L addr width allocation contents env sizes

theorem layout_delete (E : Edges Γ) (L : LocalLifetimes Γ) (addr : LayoutPath Γ)
    (width allocation : LayoutWidth Γ) (contents : LayoutContents Γ)
    (sizes : ∀ env : Env GF Γ, DeleteWidths env width allocation contents) :
    (deleteInstruction E L addr width allocation contents).Valid GF :=
  fun env => layout_delete_at E L addr width allocation contents env (sizes env)

/-- A proper slice cannot meet both equalities of the frozen delete rule. -/
theorem DeleteWidths.not_partial (env : Env GF Γ) (width allocation : LayoutWidth Γ)
    (contents : LayoutContents Γ) (proper : (contents.interp env).1 < allocation.interp env) :
    ¬ DeleteWidths env width allocation contents :=
  fun sizes => (Nat.ne_of_lt proper) (sizes.2.trans sizes.1.symm)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
