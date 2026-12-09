module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs
public import Mathlib.Logic.Relation

@[expose] public section

/-! # Relational replay of finite VFS traces

A *step relation* `Step σ N` says which state changes a model allows for one
logged `Event N`: the operation together with its typed observed reply. A trace
is accepted from `s` to `t` when the events can be replayed one after another.

* `Replay step` is the closed reading: nothing happens between events.
* `Run env step` adds *gaps*. Before the first event, between any two events and
  after the last event the ambient relation `env` may take any finite number of
  steps (its reflexive-transitive closure). With `env` empty it is `Replay`.

Both readings are compositional: the empty trace denotes the identity
(respectively `env*`) and appending traces composes relations through an
existential midpoint (`Thms`: `replay_append`, `run_append`). The intended
reading of `Run env step s tr t` is *possibility*: there is an interleaving of
the logged events with ambient transitions leading from `s` to `t`. A trace
never says which interleaving happened; see `Scope` for what that means for
claims about external writers.

`storeRel` makes the merged store model of `Spec.Vfs` (`storeStep`, #9716) a
deterministic step relation: an event is accepted exactly when `storeStep`
produces the logged reply.

Related work in this library and beyond:

* `Silmaril.Machine.SqliteVfs.Trace.Valid` is the same closed, inductive replay for
  the handle-level `Request` interface with an untyped-per-request `Response`.
* `Silmaril.Semantics.Brookes` is Brookes's transition-trace model (Brookes 1996,
  doi:10.1006/inco.1996.0056), where the environment may change the store between
  program segments; its stutter and mumble closure correspond here to reflexivity
  and transitivity of the gap relation `env*` (`run_append` is the cut law).
* Separating an ambient relation from local steps is the rely/guarantee split of
  Jones (1983, doi:10.1145/69575.69577): `Scope.NoExternalWriters` is a rely
  condition, `Scope.Immutable` constrains rely and guarantee together.
* `Collect.post` is the collecting semantics of abstract interpretation
  (`cousot-cousot-1977-abstract-interpretation` in `references.bib`) restricted to
  finite trace sets, and `Collect.wlp` its universal (weakest liberal) dual. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

open Relation

/-- One-event transition relation of a model with state `σ`: `step s e t` says that
from `s` the model may perform `e.op`, answer exactly `e.response` and reach `t`. -/
abbrev Step (σ N : Type) := σ → Event N → σ → Prop

variable {σ N : Type}

/-- The step relation of a functional interpreter: accept an event when the
interpreter returns the logged reply. -/
def Step.ofFun (f : σ → (o : Op N) → o.Resp × σ) : Step σ N :=
  fun s e t => f s e.op = (e.response, t)

/-- Closed replay: the events are performed in order, with no other change. -/
def Replay (step : Step σ N) : σ → Trace N → σ → Prop
  | s, [], t => s = t
  | s, e :: es, t => ∃ m, step s e m ∧ Replay step m es t

/-- A model step followed by a gap of ambient transitions. -/
def Step.thenGap (env : σ → σ → Prop) (step : Step σ N) : Step σ N :=
  fun s e t => ∃ m, step s e m ∧ ReflTransGen env m t

/-- Open replay: a leading gap, then each event followed by a gap. Gaps are finite
(possibly empty) sequences of `env` transitions, so a gap before, between and
after the events is modelled exactly once. -/
def Run (env : σ → σ → Prop) (step : Step σ N) (s : σ) (tr : Trace N) (t : σ) : Prop :=
  ∃ a, ReflTransGen env s a ∧ Replay (step.thenGap env) a tr t

/-- Starting compatibility: the trace can be replayed from `s` to *some* end. -/
def Compatible (R : σ → Trace N → σ → Prop) (s : σ) (tr : Trace N) : Prop :=
  ∃ t, R s tr t

/-- The two laws that make a trace-indexed relation compositional. -/
structure Compositional (R : σ → Trace N → σ → Prop) (unit : σ → σ → Prop) : Prop where
  nil : ∀ s t, R s [] t ↔ unit s t
  append : ∀ s u v t, R s (u ++ v) t ↔ ∃ m, R s u m ∧ R m v t

/-- The merged `Spec.Vfs` store model as a step relation: `storeStep` must produce
the logged typed reply. -/
def storeRel [DecidableEq N] : Step (Store N) N :=
  Step.ofFun storeStep

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
