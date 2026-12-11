module

public import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Defs
public import Silmaril.Logic.Lem.Standard.Cmm.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Cmm.Parameters

/-! # The linked parameter equation and the retained order certificate -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm.Parameters
open Elaboration Pattern.Partial Recursion.Nominal

variable {fs : List Surface.File} {k : Key}

section
variable (p : Prepared .hol) (b : DevelopmentWith (Parameter.rules p.patterns (policy p)) p.types fs)

/-- The optional rule changes only expression steps. Collection laws
still follow from the installed declarations, with no extra hypotheses. -/
def verify? : Option (Verified p b) :=
  verifyWith? p b ((standardPart p).trans (Parameter.component p.patterns (policy p) p.types))
    (importsOfDeclarations p b rfl rfl)

theorem hol_denotes (s : Formal b k) : s.Denotes p.patterns :=
  Proofs.denotes s (Proofs.hol s.structured)

end

theorem isabelle_denotes (p : Prepared .isabelle)
    (b : DevelopmentWith (Parameter.rules p.patterns ((Traversal.rules p.groups .isabelle).union p.rules rfl))
      p.types fs) (s : Formal b k) : s.Denotes p.patterns :=
  Proofs.denotes s (Proofs.isabelle s.structured)

end Silmaril.Logic.Lem.Standard.Cmm.Parameters
