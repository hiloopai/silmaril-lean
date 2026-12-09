module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutRead

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {A : TraitContext Γ} {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}
local bi (IProp GF)

/-- Interpret the [Tread rules](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12)
at a valuation satisfying the declared traits. The access opens the
pointee and its close restores the source state. The input and output
ownerships are the same ones placed at whatever hasty path is selected. -/
theorem LayoutRead.access_at (read : LayoutRead A E L ty)
    (env : Env GF Γ) (available : A.Satisfied env) :
    ∃ input output : Ownership GF,
      (∀ path, (read.input path).interp env = .hasty (path.interp env) input) ∧
      (∀ path, (read.output path).interp env = .hasty (path.interp env) output) ∧
      (⊢ typedRead (E.interp env) (L.interp env) input (ty.interp env).ty.own output) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_read_access read env available

theorem OneCell.interp (width : OneCell ty) (env : Env GF Γ) :
    (ty.interp env).ty.size = 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.one_cell_interp width env

/-- Frozen [S-deref](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=13)
and [`type_deref_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L218-233)
at its exact one-cell premise. The two result entries describe the
restored source path and the loaded value at the new value slot. -/
theorem LayoutRead.deref_at (read : LayoutRead A E L ty) (path : LayoutPath Γ)
    (env : Env GF Γ) (available : A.Satisfied env) (width : (ty.interp env).ty.size = 1) :
    ⊢ (read.instruction path).at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_deref_at read path env available width

/-- Uniform S-deref with structural one-cell evidence and no ambient
trait assumptions. -/
theorem LayoutRead.deref (read : LayoutRead [] E L ty) (path : LayoutPath Γ)
    (width : OneCell ty) : (read.instruction path).Valid GF :=
  fun env => read.deref_at path env (fun _ _ member => nomatch member) (width.interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
