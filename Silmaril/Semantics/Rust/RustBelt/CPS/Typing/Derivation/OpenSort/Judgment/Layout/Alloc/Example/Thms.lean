module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutAllocExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The bound pointer from new is the operand of delete. The following
jump transfers only the caller's original frame. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (n : Nat) : ⊢ program.at (atWidth env n) :=
  program_valid.instantiate (atWidth env n)

/-- The same source produces both size literals from the type valuation.
This equality also identifies the variable passed to delete. -/
theorem lowered_at_width (env : Env GF Ambient) (n : Nat) :
    program.code.interp (atWidth env n) =
      .letIn (.named "p") (newExpr (n : Int))
        (.letIn .anon (deleteExpr (n : Int) (.var "p"))
          (.app ((atWidth env n).resolveVal caller).toExpr [])) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample.lowered_at_width env n

theorem checked_two_widths (env : Env GF Ambient) :
    (⊢ program.at (atWidth env 2)) ∧ (⊢ program.at (atWidth env 5)) :=
  ⟨checked_at_width env 2, checked_at_width env 5⟩

theorem continuation_post (env : Env GF Scope) :
    (receiver.interp env).inputs #v[] = frame.interp env :=
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample
