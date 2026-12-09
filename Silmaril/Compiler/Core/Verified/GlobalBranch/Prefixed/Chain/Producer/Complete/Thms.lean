module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Alignment.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Fuel.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainCacheComplete

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open CoreAdapter Continuation ActionCache Preexec

/-- Success of source registration, full cache derivation, and the reader
passes at remaining fuel suffices for the executable to accept a checked
spine with distinct emitted IDs. All prefix and suffix cache/list checks
follow from the structural proofs; none is a premise. -/
theorem walkDerivedCache_complete {p loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (t : Tables)
    (condition : Path → TypedProfile.Pure → Option Bool) (limit : Bool) (n : Nat)
    (entries : Inline.Entries) (cache : Table) (ending : Eval) (tree : Order.Tree)
    (hi : Inline.reader t.uid limit (n+c.stores.length) c.readerPath c.reader.source = some entries)
    (hc : derive (t.scope entries.lookup condition) (n+c.stores.length) [] source = some cache)
    (he : eval (t.scope entries.lookup condition) n c.readerPath c.reader.source = some ending)
    (ht : Order.resolve (t.scope entries.lookup condition) n c.readerPath c.reader.source = some tree)
    (unique : ∀ full, eval (t.scope entries.lookup condition) (n+c.stores.length) [] source = some full →
      (full.actions.map Prod.fst).Nodup) :
    ∃ out ids, walkDerivedCache t condition limit (n+c.stores.length) c = some out ∧
      eval (t.scope entries.lookup condition) (n+c.stores.length) [] source = some ⟨out.actions,ending.drop⟩ ∧
      storeIds t c [] = some ids ∧ out.actions = ids.map (·, true) ++ ending.actions ∧
      out.po = prefixPo ids tree.plan.ids ++ tree.plan.po :=
  completeProof c t condition limit n entries cache ending tree hi hc he ht unique

/-- Invert successful full traversals into the actual suffix evaluations
and the ordered strong-prefix fold. Neither order nor activity is read
from the final action map in this decomposition. -/
theorem traversal_fold {p loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (t : Tables)
    (inl : Nat → Option Body) (cond : Path → TypedProfile.Pure → Option Bool)
    (n : Nat) (p₀ : Path) (e : Eval) (ord : Order.Tree)
    (he : eval (t.scope inl cond) (n+c.stores.length) p₀ source = some e)
    (ht : Order.resolve (t.scope inl cond) (n+c.stores.length) p₀ source = some ord) :
    ∃ (suffix : Eval) (tree : Order.Tree) (ids : List ActionId),
      eval (t.scope inl cond) n (p₀ ++ c.readerPath) c.reader.source = some suffix ∧
      Order.resolve (t.scope inl cond) n (p₀ ++ c.readerPath) c.reader.source = some tree ∧
      storeIds t c p₀ = some ids ∧ e = ⟨ids.map (·,true) ++ suffix.actions,suffix.drop⟩ ∧
      ord.plan.ids = ids ++ tree.plan.ids ∧ ord.plan.po = prefixPo ids tree.plan.ids ++ tree.plan.po :=
  traversalFoldProof c t inl cond n p₀ e ord he ht

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
