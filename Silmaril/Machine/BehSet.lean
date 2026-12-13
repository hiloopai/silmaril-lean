module

public import Silmaril.Machine.ObsTrace
public import Silmaril.Machine.BehSet.Defs
public import Silmaril.Machine.BehSet.Thms

/-! # Behaviour sets: complete lattice on raw trace predicates

Re-exports `BehSet`, `FinBehSet`, `ObsBehSet`, `Refines`, `PrefixClosed`,
`ExtensionClosed`, `toObsBehSet`, and the complete-lattice and law-closure
theorems. Also re-exports `ObsTrace` (the shared finite/infinite observation
carrier).

**Canonical specialisations:**
* `FinBehSet Event = BehSet (List Event)` — finite-trace behaviour set.
* `ObsBehSet Event = BehSet (ObsTrace Event)` — combined finite+infinite.

**Refinement direction:** `A ≤ B` (`A ⊆ B`) means A is a stricter
implementation of B — every A-observation is also a B-observation.
SC ≤ TSO is proved in `Machine.MemoryModel.ScTso`.

**Embedding.** `toObsBehSet : FinBehSet Event → ObsBehSet Event` tags each
finite trace `es` as `ObsTrace.finite es`. The `toObsBehSet_le_iff` theorem
(in `BehSet.Thms`) confirms this is order-reflecting.
-/
