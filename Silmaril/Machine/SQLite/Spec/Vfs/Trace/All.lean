module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Scope.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Collect.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.ScopedView.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.ProgramModels.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Integration.Thms

/-! # Typed VFS traces: public API and guide

Import this module for the whole trace API. Worked examples are in
`Trace/Integration/Examples.lean`.

## Layers

* `Trace.Thms`: `Event N` (an operation and its typed reply), `Trace N`, `TraceSet N`;
  renaming, filters, concatenation and the power-set lattice.
* `Program.Thms`: complete (`Free.Runs`) and prefix (`Free.Prefix`) traces of
  `Free N α`, `Free.foldTrace`, and deterministic replay `Trace.Replays step`.
* `Interleaving.Thms`: per-name `bundle`, `interleavings` fibers and the Galois
  connection `Interleaving.gc` between `bundles` and `traces`.
* `Models.*.Thms`: relational `Replay`/`Run` with ambient gaps, scopes, anchored
  readings, collected ends, the snapshot shapes, and scoped notions through a view
  (`Models.ScopedView.Thms`).
* `ProgramModels.Thms`, `Integration.Thms`: the seam
  `Replay (Step.ofFun f) ↔ Trace.Replays f` and its store corollaries.

## Applying the API to an arbitrary set of names

Names are any type `N`. To work with a set `S : Set N` of names:

* keep the events on `S` with `t.restrict (· ∈ S)` (`TraceSet.restrict` on sets);
* change the name type to `↥S` with `t.toSubtype (· ∈ S)`; re-embedding along
  `Subtype.val` gives the filter back (`Trace.toSubtype_mapName_val`);
* pull a filter back along a renaming `f` with `Trace.mapName_restrict_mem`: filtering
  `t.mapName f` by `S` is renaming `t` filtered by `f ⁻¹' S`;
* per name: `Interleaving.project n t`, and `Bundle.restrict` with
  `Interleaving.bundle_restrict`.

The filters need `DecidablePred (· ∈ S)`: a `Finset` or a decidable predicate gives a
computable filter; for an arbitrary `Set` use `Classical.decPred`, which keeps every
theorem available but makes the filter noncomputable.

## Which statements need `DecidableEq N`

No equality on names is needed for renaming, concatenation, the trace-set lattice,
`TraceSet.image ⊣ TraceSet.preimage`, `Free.Runs`/`Free.Prefix`/`Free.foldTrace`, and the
generic models `Replay`, `Run`, `Throughout`, `Frozen`, `post` and `wlp`.

`DecidableEq N` is needed where a name must be compared:

* the executable replay `Event.respFor?`, `Free.resume`, `Free.replay`,
  `Free.complete?` (does this event answer this operation?);
* `Interleaving.project`, `bundle`, `interleavings`, `bundles`, `traces` (which events
  belong to name `n`?);
* every concrete store model, `storeStep`/`storeRel`, `totalStep`, `treeStep`
  (`Store.set` updates one name).

## Why noninjective renamings lose bundle naturality

Renaming along `f` merges the local traces of all names with the same image. The local
trace of a merged name records the order of the colliding events, which a source
bundle has forgotten: `Interleaving.exists_bundle_naturality_iff` says a map
`g : Bundle N → Bundle N'` with `bundle (t.mapName f) = g (bundle t)` exists exactly
when `f` is injective. In the same way, `TraceSet.image` preserves meets only under an
injective `f` (`TraceSet.image_inter`, counterexample `TraceSet.image_inter_ne`), and
store replay transports along injective maps (`Trace.Models.replay_storeRel_mapName`).
Renaming of traces, trace sets and programs needs no hypothesis.

## From a start to an end

A model is a relation `R : σ → Trace N → σ → Prop` (`Replay step`, `Run env step`, or
one of the anchored readings). There are two ways to use it.

* **start → end, by append and witness.** `replay_append` and `run_append` split
  `R s (u ++ v) t` into `R s u m ∧ R m v t` for some midpoint `m`; `Compatible R s tr`
  is `∃ t, R s tr t`. A deterministic model has at most one end
  (`replay_ofFun_unique`).
* **Collecting reachable ends.** `post R T s` is the set of ends reachable from
  `s` along some trace of `T`. It preserves unions (`post_iUnion`) and, for a fixed
  start, is left adjoint to `traceWlp` (`gc_post_traces`). If `R` is compositional,
  concatenation of trace sets becomes composition of reachable ends (`post_seq`).
  Membership in `wlp R T Q` requires every reachable end to lie in `Q`. It places
  no condition on intermediate states. For a deterministic model and **one** trace
  `tr` compatible with `s`, an end in `Q` exists exactly when `s ∈ wlp R {tr} Q`
  (`exists_iff_wlp_of_unique`). Different traces can reach different ends.

`Trace.Models.Free.run_fold_storeHandler_iff_post` connects programs to collected ends;
`Free.run_foldTrace_storeHandler_iff_replay` connects logged store runs to closed
optional-blob replay.

## Writers, scopes and immutability

`Scope.global`, `Scope.vfs n` and `Scope.path n p` select files. `NoExternalWriters S
env` is an assumption on the ambient relation only: gaps do not change scoped contents.
It does not track the logged actor, whose writes are a separate, log-level property
(`NoWriteAttempts`). `Immutable` is effectwise and holds of the whole run.
`Throughout`, `Frozen` and `Immutable` are existential: some interleaving explains the
log with every visited state in the invariant. They are not claims about every hidden
run, and `wlp` is not their universal version: it constrains reachable end states only.
No statement here quantifies over all run histories.

**Other snapshot shapes.** The scoped notions are stated for any state `σ` observed as
optional blobs through `obs : σ → Store N`: `AgreeVia`, `NoExternalWritersVia`,
`QuietVia` and `ImmutableVia`. With `obs = id` they are `Store.AgreeOn`,
`NoExternalWriters`, `Quiet` and `Immutable` (`immutableVia_id`, …). Use
`obs = Store.ofTotal` for total blobs (`agreeVia_ofTotal_iff`,
`immutableVia_ofTotal_of_noWriteAttempts`) and `obs = Store.ofTrees` for trees
(`agreeVia_ofTrees_iff`, `immutableVia_ofTrees_of_noWriteAttempts`). The global,
per-VFS and per-path scopes apply unchanged (`immutableVia_anti`).

**File view versus whole state.** `Immutable`/`ImmutableVia obs S` is *file-view*
immutability: the presence and bytes of each file observed at a path in scope stay
fixed. Through `Store.ofTrees` this says nothing about tree shape that no path
observes: an empty directory may appear or disappear (shape-change counterexample in
`Models.Checks`). Whole-state immutability, shape included, is `Frozen id` on the
tree state. It implies every scoped view (`immutableVia_of_frozen_id`), and the
converse fails.

## Limits

* Data plane only: `read`, `write` and `fileSize`. Open, close, truncate, sync and
  locking stay in `Silmaril.Machine.SqliteVfs`.
* Traces are finite and `Free` programs terminate.
* `Tree` is a snapshot shape, not an operating-system filesystem: no creation,
  deletion, directories as objects, links, permissions or `.`/`..` normalisation.
* A file at the root of a VFS tree is unreachable. `decodePath` never returns `[]`
  (`decodePath_ne_nil`; `decodePath "" = [""]`), so `Store.ofTrees` never sees a root
  file (`ofTrees_root_file`), and every operation on it answers `invalidHandle`. Paths
  address files only below a directory root.

## Not proved here (follow-up)

* Product models: for `storeRel`, a closed replay of `t` should be the family of
  per-name replays of `Interleaving.project n t` on each name's component, making the
  set of accepted traces saturated (`Interleaving.Saturated`). This file states
  neither direction.
* Closed replay of a renamed trace along a noninjective `f`, with merged stores. -/
