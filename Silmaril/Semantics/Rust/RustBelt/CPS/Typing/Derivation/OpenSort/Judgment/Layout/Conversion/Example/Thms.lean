module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutConversionExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem extraction : LayoutExtract external locals instruction.input frame frame :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample.extraction

theorem specialized_extraction (width : Nat) :
    let σ : Substitution Scope Ambient := instantiateType width
    LayoutExtract (external.replace σ) (locals.replace σ)
      (instruction.input.subst σ) (frame.subst σ) (frame.subst σ) :=
  extraction.subst (instantiateType width)

theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample.program_valid

theorem checked_at_two_widths (env : Env GF Ambient) :
    (⊢ program.at (atWidth env 2)) ∧ (⊢ program.at (atWidth env 5)) :=
  ⟨program_valid (atWidth env 2), program_valid (atWidth env 5)⟩

theorem addresses (env : Env GF Ambient) :
    address.interp (atWidth env 2) =
      .binOp .offset ((Path.root storage).interp (atWidth env 2)) (.lit (.int 2)) ∧
    address.interp (atWidth env 5) =
      .binOp .offset ((Path.root storage).interp (atWidth env 5)) (.lit (.int 5)) :=
  ⟨rfl, rfl⟩

/-- The actual loaded value is delivered with the restored short view,
the original long view and the unrelated linear resource. -/
theorem continuation_post (env : Env GF Scope) (result : Value) :
    (contract.interp env).inputs #v[result] =
      (readAccess.output address).interp env ::
        .hasty result.toExpr (pointee.interp env).ty.own :: frame.interp env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample.continuation_post env result

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample
