module

public import Silmaril.Cerberus.Bmc.CoreAdapter.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreFiniteSmt

open Preexec Silmaril.Logic.Smt

/-- Lower the admitted Core expression, then compile the supplied valuations
using the caller's metadata for the resulting pre-execution. -/
def lowerScript {M : MemoryModel} {a bty sym σ : Type}
    (facts : CoreAdapter.Facts M a bty sym σ) (e : Core.Expr M a bty sym)
    (deps : DependencyCandidates) (metadata : (p : Preexecution σ) → PreexecSmt.Metadata p)
    (domain : List σ) : Except CoreAdapter.Error Script :=
  (CoreAdapter.lowerPreexec facts e deps).map fun p => PreexecSmt.FiniteValuations.script (metadata p) domain

end Silmaril.Cerberus.Bmc.CoreFiniteSmt
