module

public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Single.Equations
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Single.Models

/-! # Unique interpretation of the single written nominal match -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single
open Core Elaboration Standard.Denotation.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {w v : World}

/-- Existence and uniqueness, with every used library operation
interpreted in the preceding model. No assumption on a prior predicate. -/
theorem Matrix.equations {d} (m : Matrix P t w s d) (M : @Model w.types w.frag)
    (law : m.laws M) (δ : TyEnv 0) (f : m.Fn δ) :
    m.Satisfies M δ f ↔ f = m.fold M δ :=
  Proofs.equations m M law δ f

variable {d : Surface.Decl} {p : Publication} {e : Extension w v}

/-- Applies to arbitrary policies. Only the independently specified
incoming symbols require realization, including the unnamed slot. -/
theorem input_law {policy : Development.InstallPolicy}
    (i : Reconstruction.Whole.Installation (contract P t) e s d p) (hit : Matches P t i) :
    inputLaw policy (meaning P t) i :=
  Proofs.law i hit

/-- The designated runtime satisfies the input conditions and the
actual exported symbol uniquely solves the written source equations. -/
theorem Job.runtime (j : Job P t e s d p) : j.Solves (v.runtimeAt e.types_eq) :=
  Proofs.runtime j

end Silmaril.Logic.Lem.Recursion.Nominal.Single
