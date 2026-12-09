module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Lifetime.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutBorrowExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBorrowExample

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Split an owned product, borrow its field, reborrow under a fresh child,
and read there. Ending the child restores the parent view, and ending
the parent restores the owner for reassembly before the jump. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBorrowExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (n : Nat) : ⊢ program.at (atWidth env n) :=
  program_valid.instantiate (atWidth env n)

/-- The field offset and original allocation denominator at two valuations. -/
theorem loan_layouts (env : Env GF Ambient) :
    loanLayout (atWidth env 2) = (2, 3) ∧ loanLayout (atWidth env 5) = (5, 6) :=
  ⟨rfl, rfl⟩

theorem continuation_post (env : Env GF Scope) :
    (receiver.interp env).inputs #v[] = whole.interp env :: unrelated.interp env :=
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBorrowExample
