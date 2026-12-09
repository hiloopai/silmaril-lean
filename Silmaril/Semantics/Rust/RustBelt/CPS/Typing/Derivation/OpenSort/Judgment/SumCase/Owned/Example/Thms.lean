module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Owned.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortOwnedSumCaseExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.OwnedSumCaseExample

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Each runtime tag sends all three owned parts and the caller frame to
its own existing continuation. The paths are relative to the passed base. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.OwnedSumCaseExample.program_valid

/-- The variable arm's allocation denominator, payload width, padding
offset and padding width at two valuations of the same type variable. -/
theorem variable_layouts (env : Env GF Ambient) :
    variableLayout (atWidth env 1) = (5, 1, 2, 3) ∧
      variableLayout (atWidth env 6) = (7, 6, 7, 0) :=
  ⟨rfl, rfl⟩

theorem checked_at_width (env : Env GF Ambient) (width : Nat) : ⊢ program.at (atWidth env width) :=
  program_valid.instantiate (atWidth env width)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.OwnedSumCaseExample
