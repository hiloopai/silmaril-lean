module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Defs

@[expose] public section

/-! # Start, start-end and throughout readings of a state predicate

Given an open replay `Run env step`, a state predicate `I` can be read three ways:

* `AtStart I`: `I` holds of the start state;
* `AtStartEnd I`: `I` holds of the start and the end state, nothing said in between;
* `Throughout I`: there is a run all of whose states satisfy `I`: the start, every
  state after a model step, every state inside a gap, and hence the end.

`Throughout` is built by *gating* both relations (each transition must land in `I`)
and anchoring the start, so it is again a `Run` and inherits its append law.
`Frozen view` is `Throughout` for the predicate "the view equals its value at the
start", which anchors every visited state to the start rather than only comparing
endpoints. A change that is later undone satisfies `AtStartEnd` but not `Frozen`.

All three are existential over interleavings: they say some run with these
properties explains the trace, not that every possible run has them. The universal
(demonic) reading over ends is `Collect.wlp`. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

open Relation

variable {σ N α : Type}

/-- Keep the transitions of `r` whose target satisfies `I`. -/
def Gate (I : σ → Prop) (r : σ → σ → Prop) : σ → σ → Prop :=
  fun a b => r a b ∧ I b

/-- Keep the model steps whose target satisfies `I`. -/
def Step.gate (I : σ → Prop) (step : Step σ N) : Step σ N :=
  fun s e t => step s e t ∧ I t

/-- `I` holds at the start of a run. -/
def AtStart (I : σ → Prop) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (tr : Trace N) (t : σ) : Prop :=
  I s ∧ Run env step s tr t

/-- `I` holds at the start and at the end of a run. -/
def AtStartEnd (I : σ → Prop) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (tr : Trace N) (t : σ) : Prop :=
  I s ∧ Run env step s tr t ∧ I t

/-- Some run satisfies `I` in every state it visits, endpoints included. -/
def Throughout (I : σ → Prop) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (tr : Trace N) (t : σ) : Prop :=
  I s ∧ Run (Gate I env) (step.gate I) s tr t

/-- Some run keeps `view` fixed at its start value in every visited state. -/
def Frozen (view : σ → α) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (tr : Trace N) (t : σ) : Prop :=
  Throughout (fun x => view x = view s) env step s tr t

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
