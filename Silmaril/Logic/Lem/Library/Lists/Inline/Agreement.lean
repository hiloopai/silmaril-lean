module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline
open Core Elaboration Directives.Linker
variable {n : Nat} {a : Ty n}

/-- The replacement preserves the entire polymorphic interpretation.
Use Same.isabelle or Same.hol with the appropriate target representation. -/
theorem Evidence.same {w : Frame} {g u : Closed w.frag a} (h : Evidence w g u) :
    Same w u g :=
  Proofs.same h

theorem Evidence.value {w : World} {g u : Closed w.frag a} (h : Evidence w.frame g u) :
    @Term.value _ w.types _ _ w.runtime u = @Term.value _ w.types _ _ w.runtime g :=
  funext fun δ => h.same δ _

end Silmaril.Logic.Lem.Library.Lists.Inline
