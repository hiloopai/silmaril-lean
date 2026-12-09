module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open Core CoreAdapter Preexec

/-- Tables for one owner/invocation. `emitted` is the singleton leaf emission,
not the enclosing UID's transitive list. `children` is the list cached by
`do_actions_e` and read by `do_po_e`. -/
structure Tables where
  uid : Path → Option Nat
  emitted : Nat → Option ActionId
  children : Nat → Option (List ActionId)

def Tables.leaf (t : Tables) (path : Path) : Option ActionId :=
  (t.uid path).bind t.emitted

def Tables.ids (t : Tables) (path : Path) : Option (List ActionId) :=
  (t.uid path).bind t.children

/-- One already-evaluated guard per supplied action. The suffix is an explicit
cut: its action guards and internal order are not produced by this walk. -/
structure Output where
  actions : List (ActionId × Bool)
  po : Edges
  deriving DecidableEq

def Output.ids (a : Output) : List ActionId := a.actions.map Prod.fst

/-- Pinned Cartesian order for the singleton left child of `Esseq`. -/
def fan (id : ActionId) (right : List ActionId) : Edges := cartesian [id] right

def prefixPo : List ActionId → List ActionId → Edges
  | [], _ => []
  | i :: is, suffix => fan i (is ++ suffix) ++ prefixPo is suffix

/-- Replay the scalar prefix part of `do_actions_e` and `do_po_e`. A checked
left expression is a bound store, so its drop-continuation is false and the
right actions keep their evaluated guards. The left child is already positive.
Only the child action-list caches are read here; the final `mk_preexec`
action-map translation is a separate step. -/
def walk {p loc marker ci} (t : Tables) (ending : Output) :
    {source : Body} → {raw : Core.Dynamics.EE} → {budget : Nat} → {rows : List SourceRow} →
      Spine p loc marker ci source raw budget rows → Path → Option Output
  | _, _, _, _, .ending _, _ => some ending
  | _, _, _, _, .store _ _ _ _ _ _ _ _ _ _ _ tail, path => do
    let i ← t.leaf (path ++ [0,0])
    let rest ← walk t ending tail (path ++ [1])
    let l ← t.ids (path ++ [0])
    let r ← t.ids (path ++ [1])
    if l = [i] ∧ r = rest.ids then
      some ⟨(i,true) :: rest.actions, cartesian l r ++ rest.po⟩
    else none

/-- Reindex prefix store paths, independently of the reducer's child UID
caches or any Preexec IDs/ranks. -/
def storeIds {p loc marker ci source raw budget rows}
    (t : Tables) (spine : Spine p loc marker ci source raw budget rows) (path : Path) :
    Option (List ActionId) :=
  spine.stores.mapM fun s => t.leaf (path ++ s.1)

def Tables.scope (t : Tables) (inline : Nat → Option Body)
    (condition : Path → TypedProfile.Pure → Option Bool) : Continuation.Scope :=
  ⟨t.uid, inline, t.emitted, condition⟩

/-- Derive the suffix action list (including guards) by evaluating its
actual source, with the same scoped leaf lookup as the prefix. The suffix
raw order is still supplied; it is not computed from the active list. -/
def walkWithSuffix {p loc marker ci source raw budget rows}
    (t : Tables) (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (suffixFuel : Nat) (suffixPo : Edges) (spine : Spine p loc marker ci source raw budget rows) : Option Output := do
  let ending ← Continuation.eval (t.scope inline condition) suffixFuel spine.readerPath spine.reader.source
  walk t ⟨ending.actions, suffixPo⟩ spine []

/-- Compute suffix guards and raw order independently, check their full ID
lists (including inactive rows), then attach the certified store prefix.
The earlier cut-based entry points remain available. -/
def walkComputedSuffix {p loc marker ci source raw budget rows}
    (t : Tables) (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows) : Option Output := do
  let scope := t.scope inline condition
  let tree ← Continuation.Order.resolve scope fuel spine.readerPath spine.reader.source
  let order ← tree.replay t.children
  let ending ← Continuation.eval scope fuel spine.readerPath spine.reader.source
  if ending.actions.map Prod.fst = order.ids then
    let out ← walk t ⟨ending.actions,order.po⟩ spine []
    if out.ids.Nodup then some out else none
  else none

/-- Source-register the terminal reader continuations before running the
same guard/order pipeline. The owner UID allocation and condition valuation
are still supplied, but no pair of inline bodies is provided by the caller. -/
def walkSourceInline {p loc marker ci source raw budget rows} (t : Tables)
    (condition : Path → TypedProfile.Pure → Option Bool) (underLimit : Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows) : Option Output := do
  let entries ← Continuation.Inline.reader t.uid underLimit fuel spine.readerPath spine.reader.source
  walkComputedSuffix t entries.lookup condition fuel spine

/-- Derive the UID cache from the full source action traversal, including
all checked prefix nodes, before the order pass. `t.children` is not used.
UID assignments and the branch condition remain incoming scope facts. -/
def walkDerivedCache {p loc marker ci source raw budget rows} (t : Tables)
    (condition : Path → TypedProfile.Pure → Option Bool) (underLimit : Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows) : Option Output := do
  let entries ← Continuation.Inline.reader t.uid underLimit fuel spine.readerPath spine.reader.source
  let cache ← Continuation.ActionCache.derive (t.scope entries.lookup condition) fuel [] source
  walkComputedSuffix {t with children := cache.cache} entries.lookup condition fuel spine

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
