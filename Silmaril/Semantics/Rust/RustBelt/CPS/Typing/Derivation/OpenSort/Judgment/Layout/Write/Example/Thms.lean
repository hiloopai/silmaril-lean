module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutWriteExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutWriteExample

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Store a linear box after an open prefix and jump to the existing
continuation with that initialized slice, the prefix and the caller frame. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutWriteExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (width : Nat) : ⊢ program.at (atWidth env width) :=
  program_valid.instantiate (atWidth env width)

/-- The two valuations change the destination and the denominator of
both slices. Only the destination's one cell is written. -/
theorem write_layouts (env : Env GF Ambient) :
    destination.interp (atWidth env 2) =
      .binOp .offset ((Path.root base).interp (atWidth env 2)) (.lit (.int 2)) ∧
    destination.interp (atWidth env 4) =
      .binOp .offset ((Path.root base).interp (atWidth env 4)) (.lit (.int 4)) ∧
    allocation.interp (atWidth env 2) = 3 ∧ allocation.interp (atWidth env 4) = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutWriteExample
