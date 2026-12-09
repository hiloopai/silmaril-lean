module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutReadExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutReadExample

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Move the box in the cell after the open prefix. The existing
continuation receives the actual box, the uninitialized source slice,
the prefix slice with its original deallocation share, and the frame. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutReadExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (width : Nat) : ⊢ program.at (atWidth env width) :=
  program_valid.instantiate (atWidth env width)

/-- Changing the prefix type changes both the read address and the
original allocation denominator while keeping the one-cell move. -/
theorem read_layouts (env : Env GF Ambient) :
    address.interp (atWidth env 2) = .binOp .offset ((Path.root base).interp (atWidth env 2)) (.lit (.int 2)) ∧
    address.interp (atWidth env 4) = .binOp .offset ((Path.root base).interp (atWidth env 4)) (.lit (.int 4)) ∧
    allocation.interp (atWidth env 2) = 3 ∧ allocation.interp (atWidth env 4) = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutReadExample
