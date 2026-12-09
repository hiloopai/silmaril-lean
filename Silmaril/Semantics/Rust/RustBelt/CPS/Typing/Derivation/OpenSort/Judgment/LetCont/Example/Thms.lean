module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.LetCont.Example.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLetContExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample

open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Two owned resources pass through open F-jump. The first follows the
argument slot, and the second is a lexical capture kept across re-entry. -/
theorem loop_valid : loop.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample.loop_valid

theorem program_typed (p q : Location) (lifetime : Lft) :
    ⊢ typedBody [] [(lifetime, [])] []
      (resources.interp (Substitution.environment (instantiate p q lifetime) Env.empty)) (program p q) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample.program_typed p q lifetime

theorem enters (p q : Location) : ControlStep (program p q) (reentry p q) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample.enters p q

theorem reenters (p q : Location) : ControlStep (reentry p q) (reentry p q) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample.reenters p q

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample
