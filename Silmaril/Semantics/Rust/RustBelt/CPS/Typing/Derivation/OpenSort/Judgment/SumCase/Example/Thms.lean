module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortSumCaseExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SumCaseExample

open Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- The product arm includes the outer type and one reference cell. -/
theorem payload_widths (env : Env GF Scope) :
    (zeroArm.1.interp env).ty.size = 0 ∧
      (productArm.1.interp env).ty.size = (outerType.interp env).ty.size + 1 :=
  ⟨rfl, rfl⟩

/-- The runtime tag selects one of three entry contracts. Two request
different payload layouts at the computed payload path, and the third
requires the original sum. Every continuation receives the framed box. -/
theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SumCaseExample.program_valid

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SumCaseExample
