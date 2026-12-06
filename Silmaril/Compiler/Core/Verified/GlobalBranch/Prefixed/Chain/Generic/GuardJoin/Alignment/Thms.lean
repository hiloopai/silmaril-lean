module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Alignment.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainOrderAlignment

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics CoreAdapter Preexec WitnessSmt RankedReplay GuardValue Producer
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length}

theorem leaf_lookup (a : Ranked.Projection q slot) (u : Inputs) (unique : UniqueUIDs a u)
    (inl : Nat → Option Body) (cond : Path → TypedProfile.Pure → Option Bool)
    (r : Rank a.rows.length) (path : Path) (eq : a.path r = (.reader,path)) :
    ((inputs a u).tables.scope inl cond).leaf path = some (rankId r) :=
  leafLookupProof a u unique inl cond r path eq

theorem initializer_lookup (a : Ranked.Projection q slot) :
    occurrenceId a .initializer (Stage.path .create) = some 0 ∧
    occurrenceId a .initializer (Stage.path .store) = some 1 := initializerLookupProof a

/-- The normalized source still supplies both initializer rows and all
reader positions before either initial-thread or activity filtering. -/
theorem source_supply (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) :
    (source a l tid).actions.map Action.id = 0 :: 1 :: (inventory a tid).map Prod.fst :=
  sourceSupplyProof a l tid

/-- At arbitrary admitted prefix length, the successful scoped build and
ranked source agree on the ordered static guards and the *raw* candidate
list. The reader cut is local to the terminal frame. No prefix relation,
final action-map agreement, or deduplication is a premise. -/
theorem build_alignment (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) (u : Inputs)
    (unique : UniqueUIDs a u) (n : Nat) (condition : Path → TypedProfile.Pure → Option Bool)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : Scoped.build q.body.spine ⟨(inputs a u).tables,(inputs a u).globalEmit,condition,
      u.underLimit,u.pureExpand⟩ _ = some o) (cut : Cut a o.scope n) :
    o.reader.actions = inventory a tid ∧ o.raw.prod = (source a l tid).order :=
  buildAlignProof a l tid u unique n condition o h cut

/-- Recover the operational provenance of a successful read-fed run; in
particular the callback is the one used by the successful scoped build. -/
theorem run_origin (g : Checked a l tid) (u : Inputs) (n : Nat) (o : Scoped.Result p n q.source)
    (h : run g z u n = some o) :
    ∃ condition, Scoped.Origin ⟨(inputs a u).tables,(inputs a u).globalEmit,condition,u.underLimit,u.pureExpand⟩ o :=
  runOriginProof g u n o h

/-- The same relation alignment holds for a run fed by accepted local
choices, or by choices with reflected pinned read agreement. Here the
cut includes checking the evaluated condition at its actual occurrence;
no condition is supplied separately to `run`. -/
theorem run_alignment (g : Checked a l tid) (u : Inputs) (unique : UniqueUIDs a u) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : run g z u _ = some o) (cut : Cut a o.scope n) :
    o.reader.actions = inventory a tid ∧ o.raw.prod = (source a l tid).order := by
  simp only [run, Scoped.buildFromRead,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,eq⟩ := h
  exact build_alignment a l tid u unique n _ o eq cut

/-- Optional checked view: no comparison of returned full inventories or
raw edges is performed by this wrapper. -/
def alignedRun (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length)
    (u : Inputs) (n : Nat) : Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source //
      o.reader.actions = inventory a tid ∧ o.raw.prod = (source a l tid).order} := do
  let ⟨unique⟩ ← checkUIDs a u
  let ⟨o,h⟩ ← (run g z u _).attach
  let ⟨cut⟩ ← checkCut a o.scope n
  return ⟨o,run_alignment g u unique n o h cut⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
