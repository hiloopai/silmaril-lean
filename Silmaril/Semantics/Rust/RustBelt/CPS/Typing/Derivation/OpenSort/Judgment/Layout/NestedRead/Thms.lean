module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.NestedRead.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutNestedRead

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ} {κ : LftTerm Γ}

/-- Published S-deref-bor-own and S-deref-bor-bor for both outer reference
modes. Reuses the four frozen
[borrowed dereference laws](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L86-203).
The single pointer cell is loaded at the interpreted layout path, and the
local lifetime context is restored by the semantic accessors. -/
theorem LayoutNestedRead.sound (read : LayoutNestedRead E L κ) (kind : CaseBorrow)
    (ty : LayoutType Γ) (path : LayoutPath Γ) : (read.instruction kind ty path).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_nested_read read kind ty path

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
