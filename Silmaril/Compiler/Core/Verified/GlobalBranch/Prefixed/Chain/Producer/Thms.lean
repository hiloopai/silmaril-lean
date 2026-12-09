module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainProducer

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open CoreAdapter Preexec

/-- Every accepted prefix UID replay emits exactly the mapped prefix leaves
with true guards. Its raw order adds the pinned sequence cross-products,
in order, without changing any suffix guards or internal edges. -/
theorem walk_exact {p loc marker ci source raw budget rows} (t : Tables) (ending out : Output)
    (spine : Spine p loc marker ci source raw budget rows) (path : Path)
    (h : walk t ending spine path = some out) :
    ∃ ids, storeIds t spine path = some ids ∧
      out.actions = ids.map (·, true) ++ ending.actions ∧
      out.po = prefixPo ids ending.ids ++ ending.po :=
  exactProof t ending out spine path h

/-- A suffix leaf-emission join suffices to identify the producer IDs with
all checked body paths, in order. The premise does not constrain prefix IDs
or identify source UIDs with action IDs. -/
theorem walk_inventory {p loc marker ci source raw budget rows} (t : Tables) (ending out : Output)
    (spine : Spine p loc marker ci source raw budget rows)
    (h : walk t ending spine [] = some out)
    (hs : (ReaderRows spine.reader).mapM (fun r => t.leaf (spine.readerPath ++ r.1)) = some ending.ids) :
    rows.mapM (fun r => t.leaf r.1) = some out.ids :=
  inventoryProof t ending out spine h hs

theorem fan_eq (i : ActionId) (xs : List ActionId) : fan i xs = (xs.map (i, ·)).reverse :=
  fanProof i xs

/-- The prefix contributes exactly the edges from a prefix occurrence to a
later prefix occurrence or any suffix occurrence, even if the suffix guard
is false. The theorem does not require numeric ordering of action IDs. -/
theorem mem_prefixPo (i j : ActionId) (ids suffix : List ActionId) :
    (i,j) ∈ prefixPo ids suffix ↔
      ∃ before after, ids = before ++ i :: after ∧ j ∈ after ++ suffix :=
  prefixPoProof i j ids suffix

/-- If the resolved reader action-map entries all name the same thread, the
`mk_preexec` same-thread filter preserves the entire prefix contribution. -/
theorem prefix_filter (ids suffix : List ActionId) (threadOf : ActionId → ThreadId) (tid : ThreadId)
    (h : ∀ i ∈ ids ++ suffix, threadOf i = tid) :
    (prefixPo ids suffix).filter (fun (i,j) => threadOf i == threadOf j) = prefixPo ids suffix :=
  prefixFilterProof ids suffix threadOf tid h

/-- Once the source suffix traversal succeeds, the composed producer keeps
its guards and adds the mapped, always-active prefix and exact prefix order. -/
theorem walkWithSuffix_exact {p loc marker ci source raw budget rows} (t : Tables)
    (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (fuel : Nat) (po : Edges) (spine : Spine p loc marker ci source raw budget rows)
    (ending : Continuation.Eval) (out : Output)
    (he : Continuation.eval (t.scope inline condition) fuel spine.readerPath spine.reader.source = some ending)
    (h : walkWithSuffix t inline condition fuel po spine = some out) :
    ∃ ids, storeIds t spine [] = some ids ∧
      out.actions = ids.map (·, true) ++ ending.actions ∧
      out.po = prefixPo ids (ending.actions.map Prod.fst) ++ po := by
  simp only [walkWithSuffix, he] at h
  exact walk_exact t ⟨ending.actions,po⟩ out spine [] h

/-- The composition uses exactly the computed suffix's raw edges, and
rejects an ID-list mismatch or a collision across the two slices. -/
theorem walkComputedSuffix_iff {p loc marker ci source raw budget rows} (t : Tables)
    (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows)
    (tree : Continuation.Order.Tree) (order : Continuation.Order.Plan) (ending : Continuation.Eval) (out : Output)
    (ht : Continuation.Order.resolve (t.scope inline condition) fuel spine.readerPath spine.reader.source = some tree)
    (hr : tree.replay t.children = some order)
    (he : Continuation.eval (t.scope inline condition) fuel spine.readerPath spine.reader.source = some ending) :
    walkComputedSuffix t inline condition fuel spine = some out ↔
      ending.actions.map Prod.fst = order.ids ∧
        walk t ⟨ending.actions,order.po⟩ spine [] = some out ∧ out.ids.Nodup :=
  computedSuffixProof t inline condition fuel spine tree order ending out ht hr he

/-- The composed raw edge list is the pinned ordered prefix contribution
followed by the structural suffix plan, not a caller-supplied relation. -/
theorem walkComputedSuffix_exact {p loc marker ci source raw budget rows} (t : Tables)
    (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows)
    (tree : Continuation.Order.Tree) (ending : Continuation.Eval) (out : Output)
    (ht : Continuation.Order.resolve (t.scope inline condition) fuel spine.readerPath spine.reader.source = some tree)
    (hr : tree.replay t.children = some tree.plan)
    (he : Continuation.eval (t.scope inline condition) fuel spine.readerPath spine.reader.source = some ending)
    (h : walkComputedSuffix t inline condition fuel spine = some out) :
    ∃ ids, storeIds t spine [] = some ids ∧ out.actions = ids.map (·, true) ++ ending.actions ∧
      out.po = prefixPo ids tree.plan.ids ++ tree.plan.po := by
  obtain ⟨same, hwalk, _⟩ := (walkComputedSuffix_iff t inline condition fuel spine tree _ ending out ht hr he).mp h
  obtain ⟨ids, hm, ha, hp⟩ := walk_exact t ⟨ending.actions,tree.plan.po⟩ out spine [] hwalk
  exact ⟨ids, hm, ha, (congrArg (fun ys => prefixPo ids ys ++ tree.plan.po) same) ▸ hp⟩

theorem walkSourceInline_eq {p loc marker ci source raw budget rows} (t : Tables)
    (condition : Path → TypedProfile.Pure → Option Bool) (underLimit : Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows) (entries : Continuation.Inline.Entries)
    (h : Continuation.Inline.reader t.uid underLimit fuel spine.readerPath spine.reader.source = some entries) :
    walkSourceInline t condition underLimit fuel spine = walkComputedSuffix t entries.lookup condition fuel spine := by
  simp [walkSourceInline, h]

theorem walkDerivedCache_eq {p loc marker ci source raw budget rows} (t : Tables)
    (condition : Path → TypedProfile.Pure → Option Bool) (underLimit : Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows)
    (entries : Continuation.Inline.Entries) (log : Continuation.ActionCache.Table)
    (hi : Continuation.Inline.reader t.uid underLimit fuel spine.readerPath spine.reader.source = some entries)
    (hd : Continuation.ActionCache.derive (t.scope entries.lookup condition) fuel [] source = some log) :
    walkDerivedCache t condition underLimit fuel spine =
      walkComputedSuffix {t with children := log.cache} entries.lookup condition fuel spine := by
  simp [walkDerivedCache, hi, hd]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
