module

public import Silmaril.SSA.BasePreservation.Escape.Defs

/-!
# Models of the base SSA inference rules

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md)
designed the base calculus in *ssa-v2*. The [guide](README.md) explains
which predicate-indexed tests of its record equations this topic excludes.
-/

@[expose] public section

namespace SSA.RecordEntailment.Grade
open SSA.Std BaseStructure BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Interpret all four judgements at once. Each original inference with true
premises must have a true conclusion. In particular, equality may be more
discriminating than equality of all observable outcomes or entry grades. -/
def Closed (X : Site.J N → Prop) : Prop :=
  ∀ {c j}, Step (specs N) (HeapTypicality.effects N) X c j → X j

end SSA.RecordEntailment.Grade
