module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Scope.Defs
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Defs

@[expose] public section

/-! # Scoped notions through an optional-blob view

`Scope` states its notions for the optional-blob `Store N`. Any other state `σ` that
can be *observed* as optional blobs through `obs : σ → Store N` gets the same
notions by composing with `obs`:

* `AgreeVia obs S a b`: the observed stores agree on the scope;
* `NoExternalWritersVia obs S env` (a rely condition) and its restriction
  `QuietVia obs S env` constrain the ambient relation only;
* `ImmutableVia obs S` is `Frozen (Store.restrict S ∘ obs)`: every visited state is
  observed to agree with the start on the scope.

With `obs = id` these are the `Scope` definitions (`Thms`: `immutableVia_id`, …).
The standard observations are `Store.ofTotal` for total blobs and `Store.ofTrees`
for directory trees.

**Path contents versus the full state.** `ImmutableVia Store.ofTrees S` freezes only
the files observable at paths in scope. Tree shape that no path observes may still
change: an empty directory can appear or disappear, and a file stored at the root
of a tree is never observable, because `decodePath` never returns the empty
component list (`Snapshot.Thms`: `decodePath_ne_nil`, `ofTrees_root_file`). To freeze
the whole tree, shape included, use `Frozen id` on the tree state. `Checks` separates
the two. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

/-- The observed stores agree on every file in scope. -/
def AgreeVia (obs : σ → Store N) (S : Scope N) (a b : σ) : Prop :=
  Store.AgreeOn S (obs a) (obs b)

/-- No ambient transition changes an observed file in scope. -/
def NoExternalWritersVia (obs : σ → Store N) (S : Scope N) (env : σ → σ → Prop) : Prop :=
  ∀ a b, env a b → AgreeVia obs S a b

/-- The ambient transitions that leave the observed scope unchanged. -/
def QuietVia (obs : σ → Store N) (S : Scope N) (env : σ → σ → Prop) : σ → σ → Prop :=
  fun a b => env a b ∧ AgreeVia obs S a b

/-- Effectwise immutability of the observed scope along some run. -/
def ImmutableVia (obs : σ → Store N) (S : Scope N) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (tr : Trace N) (t : σ) : Prop :=
  Frozen (fun x => Store.restrict S (obs x)) env step s tr t

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
