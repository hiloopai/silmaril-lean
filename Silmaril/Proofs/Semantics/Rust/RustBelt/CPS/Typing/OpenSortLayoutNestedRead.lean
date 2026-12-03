module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.NestedRead.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedRead.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Borrow Packed Shared

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ} {κ : LftTerm Γ}
local bi (IProp GF)

theorem layout_nested_read (read : LayoutNestedRead E L κ) (kind : CaseBorrow)
    (ty : LayoutType Γ) (path : LayoutPath Γ) : (read.instruction kind ty path).Valid GF := by
  intro env
  let lifetime := env.resolveLft κ
  let pointee := ty.interp env
  let address := path.interp env
  change ⊢ typedInstruction (E.interp env) (L.interp env)
    [.hasty address ((kind.layoutType κ (read.referent ty)).interp env).own]
    (.read .na1 address) (fun value =>
      [.hasty value.toExpr (((kind.layoutType κ ty).subst Substitution.weakenVal).interp
        (env.extend (s := .val) value)).own])
  simp only [LayoutType.interp_subst, Substitution.environment_weakenVal]
  cases read with
  | owned allocation alive =>
    cases kind
    · exact type_deref_uniq_own_instr _ _ lifetime address (allocation.interp env)
        pointee.size pointee.own (alive.interp env)
    · exact Shared.OwnedPointer.type_deref_shr_own_instr (allocation.interp env)
        pointee _ _ lifetime address (alive.interp env)
  | unique inner alive incl =>
    cases kind
    · exact type_deref_uniq_uniq_instr _ _ lifetime (env.resolveLft inner) address
        pointee.own (alive.interp env) (incl.interp env)
    · exact type_deref_shr_uniq_instr pointee.toPointee _ _ lifetime (env.resolveLft inner)
        address (alive.interp env) (incl.interp env)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
