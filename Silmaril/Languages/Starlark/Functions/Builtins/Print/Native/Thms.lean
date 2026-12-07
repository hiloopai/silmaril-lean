module

public import Silmaril.Languages.Starlark.Functions.Builtins.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs

import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.PrintNative

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print.Native

open Lists
open Lowering.Resolve

/-- Native name admission occurs only after lexical lookup. Captures and imports
use the corresponding lexical entries, not a separate output lookup. -/
theorem resolve_print (context : Context) : resolveReadValue context "print" =
    (if "print" ∈ context.locals then .ok (.atom (.read (.bound ⟨.local, "print"⟩)), some ⟨.local, "print"⟩)
    else if "print" ∈ context.globals then .ok (.atom (.read (.bound ⟨.global, "print"⟩)), some ⟨.global, "print"⟩)
    else if context.profile.print then .ok (.atom (.builtin .print), none)
    else .error (.lexical (.undefinedName "print"))) :=
  Proofs.Languages.Starlark.Functions.Builtins.PrintNative.resolve_print context

/-- The ordinary native invocation judgment gives exactly the reached delivery
outcome, including typed refusal and state preservation. -/
theorem invokes_print (state : State) (actual : Actual) (out : Outcome Lists.Value) :
    Invokes state .print actual out ↔ asOutcome (Delivery.deliver actual state) = out :=
  invokes_iff_invoke state .print actual out

end Silmaril.Languages.Starlark.Functions.Builtins.Print.Native
