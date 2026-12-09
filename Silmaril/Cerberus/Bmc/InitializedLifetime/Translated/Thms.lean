module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Translated.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedLifetime.Translated

public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime.Translated

open InitializedPointers

variable {v : Valuation} {globalAlloc localAlloc : Int}

/-- Both full pointer values are determined by their respective creates in
this valuation. The weak and global aliases transport the whole pointer. -/
theorem Producers.operands (h : Producers v globalAlloc localAlloc) :
    v.pointer .weakBind = some ⟨globalAlloc, v.base .globalBase⟩ ∧
      v.pointer .localBind = some ⟨localAlloc, v.base .localBase⟩ :=
  Proofs.operands h

/-- Distinct allocation IDs suffice irrespective of the base indices or the
values of the two guards and forward HB cell. -/
theorem Producers.pair_of_distinct (h : Producers v globalAlloc localAlloc) (distinct : globalAlloc ≠ localAlloc)
    {head kill : ObjectFields} (loadEval : v.pointer .weakBind = some head)
    (killEval : v.pointer .localBind = some kill) :
    head.provenance ≠ kill.provenance ∧ pair 5 v.facts head kill = true :=
  Proofs.pair_of_distinct h distinct loadEval killEval

/-- Specialize to the actual producers of Load 5 / Kill 4. Satisfaction of
the four translated binding equations is a premise, not a replay claim. -/
theorem emittedPair (h : Producers v 1 2) {head kill : ObjectFields}
    (loadEval : v.pointer .weakBind = some head) (killEval : v.pointer .localBind = some kill) :
    head.provenance ≠ kill.provenance ∧ pair 5 v.facts head kill = true :=
  h.pair_of_distinct (by decide) loadEval killEval

end Silmaril.Cerberus.Bmc.InitializedLifetime.Translated
