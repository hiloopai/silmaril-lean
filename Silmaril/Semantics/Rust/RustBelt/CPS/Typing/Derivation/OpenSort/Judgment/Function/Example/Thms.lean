module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Example.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortFunctionExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem named_intro : (namedClosure.instruction signature external locals captures).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample.named_intro

theorem anonymous_intro : (anonymousClosure.instruction signature external locals captures).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample.anonymous_intro

theorem named_call_valid : programJudgment.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample.named_call_valid

/-- The caller sequences a checked function-value instruction and applies
F-call to the actual result. The body branches on the captured Boolean,
then sends the argument box back at the selected caller lifetime. -/
theorem named_call (env : Env GF Scope) :
    ⊢ typedBody (external.interp env) (locals.interp env) (Continuations.interp [receiverContract] env)
      (callerInput.interp env) (program env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample.named_call env

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.FunctionExample
