module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainActionAlignment

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain

open CoreAdapter Continuation ActionCache

variable {p loc marker ci source raw budget rows}

/-- The full prefix traversal contains the exact reader visits at the
remaining fuel, without retagging their paths or reassigning UIDs. -/
theorem Spine.readerVisits (c : Spine p loc marker ci source raw budget rows) (s : Scope)
    (n : Nat) (root : Path) (vs : List Visit)
    (h : visits s (n+c.stores.length) root source = some vs) :
    ∃ rs, visits s n (root ++ c.readerPath) c.reader.source = some rs ∧ rs ⊆ vs :=
  readerVisitsProof c s n root vs h

/-- At the remaining fuel, the reader order pass can read the full body's
cache, without assuming any cache/list equality. -/
theorem Spine.replay_reader (c : Spine p loc marker ci source raw budget rows) (s : Scope)
    (n : Nat) (root : Path) (vs : List Visit) (cache : Table) (e : Eval) (t : Order.Tree)
    (hv : visits s (n+c.stores.length) root source = some vs)
    (hc : derive s (n+c.stores.length) root source = some cache)
    (he : eval s n (root ++ c.readerPath) c.reader.source = some e)
    (ht : Order.resolve s n (root ++ c.readerPath) c.reader.source = some t) (nd : t.plan.ids.Nodup) :
    e.actions.map Prod.fst = t.plan.ids ∧ t.replay cache.cache = some t.plan :=
  readerReplayProof c s n root vs cache e t hv hc he ht nd

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
