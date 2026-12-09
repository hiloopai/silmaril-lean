module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutBoxSubtypeExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

open Iris Iris.BI Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem pointee_subtype : LayoutPointeeSubtype external locals sourceType targetType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.pointee_subtype

theorem extraction : LayoutExtract external locals (site.inputs signature) input frame :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.extraction

theorem site_inputs_singleton :
    site.inputs signature = [argumentPath.hasty (.box targetType)] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.site_inputs_singleton

theorem specialized_extraction (width : Nat) :
    let σ : Substitution Scope Ambient := instantiateType width
    LayoutExtract (external.replace σ) (locals.replace σ)
      ((site.inputs signature).subst σ) (input.subst σ) (frame.subst σ) :=
  extraction.subst (instantiateType width)

theorem transfer : LayoutIncl (external.replace Substitution.weakenVal) (locals.replace Substitution.weakenVal)
    (site.result signature :: frame.subst Substitution.weakenVal) contract.demand :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.transfer

theorem program_valid (env : Env GF Scope) (valid : slots.Valid env) : ⊢ program.at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.program_valid env valid

theorem checked_at_width (env : Env GF Ambient) (width : Nat) : ⊢ program.at (atWidth env width) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.checked_at_width env width

theorem checked_at_two_widths (env : Env GF Ambient) :
    (⊢ program.at (atWidth env 2)) ∧ (⊢ program.at (atWidth env 5)) :=
  ⟨checked_at_width env 2, checked_at_width env 5⟩

theorem width_syntax_distinct : (.sizeOf sourceType : LayoutWidth Scope) ≠ .sizeOf targetType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.width_syntax_distinct

theorem allocation_widths (env : Env GF Ambient) :
    (.sizeOf sourceType : LayoutWidth Scope).interp (atWidth env 2) = 3 ∧
      (.sizeOf targetType : LayoutWidth Scope).interp (atWidth env 2) = 3 ∧
      (.sizeOf sourceType : LayoutWidth Scope).interp (atWidth env 5) = 6 ∧
      (.sizeOf targetType : LayoutWidth Scope).interp (atWidth env 5) = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The actual return pointer carries a full owner at the callee's
result type and the unchanged caller frame. -/
theorem continuation_post (env : Env GF Scope) (r : Value) :
    (contract.interp env).inputs #v[r] =
      let ty := (targetType.interp env).ty
      .hasty r.toExpr (ownPtrOwnership ty.size ty.size ty.own) :: frame.interp env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.continuation_post env r

/-- The first entry of the continuation demand is the input of this
checked delete at the actual returned address. -/
theorem return_delete_valid : returnedDelete.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.return_delete_valid

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample
