module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Defs

/-! # Per-name projections and interleavings of finite VFS traces

A global trace `t : Trace N` records operations on many named VFS instances in one
order. This module separates that order into two pieces of information:

* the **bundle** `bundle t : Bundle N`, which keeps, for every name `n`, the local
  trace of `n`: the events whose operation targets `n`, in order, with the name
  stripped to `Unit`;
* the **interleaving**, which is everything else: how the local traces were merged.

`interleavings b` is the fiber of `bundle` over `b`. Its recursive characterization
(`cons_mem_interleavings_iff` in `Thms`) says it is exactly the set of merges of the
local traces of `b`, choosing at each step one name whose local trace is nonempty.
`bundle_eq_bundle_iff` states that `bundle` forgets only interleaving: two traces
have the same bundle exactly when they are permutations of each other that keep
the order of the events of each name.

On trace sets, direct image `bundles` and inverse image `traces` form a Galois
connection between `TraceSet N` and `Set (Bundle N)`. This is not a product of
independent per-name marginals: `bundles S` keeps the correlation between names
that each trace of `S` exhibits. `marginals` is the lossy alternative; `Examples`
shows that the two differ.

## Names and support

Names are an arbitrary type with decidable equality. A finite trace mentions only
finitely many names, so its bundle has finite `Bundle.support`. Conversely, every
bundle of finite support is realized (`realizable_iff_support_finite`); `sequential`
builds a witness from a duplicate-free list of names covering the support. Over an
infinite name type `bundle` is therefore not surjective (`bundle_not_surjective`):
only the finitely supported functions are bundles.

## Renaming

`Trace.mapName f` transports a trace along `f : N → N'`. For an injective `f` the
bundle transports by `Bundle.extend f`: old names keep their local traces and new
names are empty. For a noninjective `f` no bundle-level map commutes with renaming
(`exists_bundle_naturality_iff`): the local trace of a merged name depends on how
the colliding source names were interleaved, which the source bundle no longer
records.

## Relation to existing work

* Two names: `interleavings` over `Bool` agrees with `Brookes.Shuffle` of the two
  tagged local traces (`mem_interleavings_bool_iff_shuffle`). `Brookes.Shuffle` is
  the shuffle of Silmaril's Brookes model, also used by
  `Semantics.ConcurrentTrace.Parallel`.
* Events on different names commute, as letters of different threads do in
  `Semantics.ConcurrentTrace`: `bundle` plays the role of the projection map of
  that trace monoid when independence is "different VFS name". This module proves
  the permutation form of the projection lemma (`bundle_eq_bundle_iff`), not the
  adjacent-swap form.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs

namespace Interleaving

variable {N N' : Type}

/-! ## Local events -/

/-- The local view of one event: its VFS name is replaced by `()`. -/
def strip (e : Event N) : Event Unit := e.mapName fun _ => ()

/-- Put a local event back on name `n`. -/
def tag (n : N) (e : Event Unit) : Event N := e.mapName fun _ => n

/-! ## Projections and bundles -/

/-- A local trace: the events of one name, with the name forgotten. -/
abbrev Local := Trace Unit

/-- The local trace of name `n` in `t`. -/
def project [DecidableEq N] (n : N) (t : Trace N) : Local :=
  (t.filter fun e => decide (e.vfsName = n)).map strip

/-- A bundle assigns a local trace to every name. -/
abbrev Bundle (N : Type) := N → Local

/-- The bundle of all per-name projections of `t`. -/
def bundle [DecidableEq N] (t : Trace N) : Bundle N := fun n => project n t

namespace Bundle

/-- The bundle with every local trace empty. -/
def empty : Bundle N := fun _ => []

/-- Namewise append of local traces. -/
def append (b c : Bundle N) : Bundle N := fun n => b n ++ c n

/-- The names whose local trace is nonempty. -/
def support (b : Bundle N) : Set N := {n | b n ≠ []}

/-- Add one event in front of the local trace of its name. -/
def cons [DecidableEq N] (e : Event N) (b : Bundle N) : Bundle N :=
  Function.update b e.vfsName (strip e :: b e.vfsName)

/-- Drop the first event of the local trace of `n`. -/
def pop [DecidableEq N] (n : N) (b : Bundle N) : Bundle N :=
  Function.update b n (b n).tail

/-- Keep the local traces of names satisfying `P` and empty the others. -/
def restrict (P : N → Prop) [DecidablePred P] (b : Bundle N) : Bundle N :=
  fun n => if P n then b n else []

/-- Transport along `f`: name `f n` gets the local trace of `n`, names outside the
range of `f` get the empty trace. Intended for injective `f`; for a noninjective `f`
`Function.extend` picks an arbitrary preimage, and no transport is natural
(`exists_bundle_naturality_iff`). -/
noncomputable def extend (f : N → N') (b : Bundle N) : Bundle N' :=
  Function.extend f b fun _ => []

/-- Namewise concatenation of bundle sets. -/
def concat (B C : Set (Bundle N)) : Set (Bundle N) := Set.image2 Bundle.append B C

end Bundle

/-- A bundle is realizable when some global trace has it. -/
def Realizable [DecidableEq N] (b : Bundle N) : Prop := ∃ t, bundle t = b

/-- All interleavings of a bundle: the fiber of `bundle` over `b`. -/
def interleavings [DecidableEq N] (b : Bundle N) : TraceSet N := {t | bundle t = b}

/-- One interleaving of the local traces of `names`, run one name after another.
It realizes `b` when `names` has no duplicates and covers the support of `b`. -/
def sequential (names : List N) (b : Bundle N) : Trace N :=
  names.flatMap fun n => (b n).map (tag n)

/-! ## Trace sets and bundle sets -/

/-- Direct image: the bundles of the traces in `S`. -/
def bundles [DecidableEq N] (S : TraceSet N) : Set (Bundle N) := bundle '' S

/-- Inverse image: every interleaving of every bundle in `B`. -/
def traces [DecidableEq N] (B : Set (Bundle N)) : TraceSet N := bundle ⁻¹' B

/-- Saturation: close `S` under changing the interleaving. -/
def saturate [DecidableEq N] (S : TraceSet N) : TraceSet N := traces (bundles S)

/-- A trace set is saturated when membership depends only on the bundle. -/
def Saturated [DecidableEq N] (S : TraceSet N) : Prop :=
  ∀ ⦃t u : Trace N⦄, bundle t = bundle u → t ∈ S → u ∈ S

/-- Independent per-name marginals: each local trace is taken from some trace of `S`,
possibly a different one for each name. This forgets correlation between names. -/
def marginals [DecidableEq N] (S : TraceSet N) : Set (Bundle N) :=
  {b | ∀ n, ∃ t ∈ S, project n t = b n}

end Interleaving

end Silmaril.Machine.SQLite.Spec.Vfs
