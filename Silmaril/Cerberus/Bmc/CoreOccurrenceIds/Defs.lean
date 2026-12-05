module

public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreOccurrenceIds

open Core CoreAdapter Preexec

/-- Procedure-local occurrence identity. A leading sentinel bit records the
path length; child slots are read least-significant bit first. The root has
ID 1. Nonbinary paths are not part of the admitted source fragment. -/
def idOf : CoreActionMetadata.Ids
  | [] => some 1
  | i :: rest => if i < 2 then (idOf rest).map (fun n => 2 * n + i) else none

/-- Strict generation with no externally supplied leaf IDs. Dependency pairs,
if any, must use this same procedure-local ID space. -/
def generate {M : MemoryModel} {a σ : Type} (ρ : CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) : Option (CoreActionMetadata.Generated σ) :=
  CoreActionMetadata.generate ρ idOf e deps

end Silmaril.Cerberus.Bmc.CoreOccurrenceIds
