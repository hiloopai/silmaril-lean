module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Defs
public import Mathlib.Data.Set.Operations

@[expose] public section

/-! # Collecting semantics of trace sets

For any trace-indexed relation `R` (`Replay step`, `Run env step`, `Throughout I …`)
and a trace set `T`, `post R T s` collects the ends reachable from `s` by *some*
trace in `T`. This is the existential (angelic, may) reading. The universal (demonic,
must, partial-correctness) reading is `wlp R T Q`: every trace of `T` that is
compatible with `s` ends in `Q`. Neither demands that `s` be compatible with any
trace: `post R T s` may be empty, and then `s ∈ wlp R T Q` holds vacuously.

`Thms` proves: `post` preserves unions of trace sets (in both arguments it is a
left adjoint, `gc_postSet` and `gc_post_traces`); for a compositional `R`,
concatenation of trace sets (`TraceSet.concat`) is relational composition of
the collected ends (`post_seq`, `postSet_seq`) and `wlp` composes contravariantly
(`wlp_seq`). -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

/-- Ends reachable from `s` along some trace of `T`. -/
def post (R : σ → Trace N → σ → Prop) (T : TraceSet N) (s : σ) : Set σ :=
  {t | ∃ tr ∈ T, R s tr t}

/-- Ends reachable from some start in `S` along some trace of `T`. -/
def postSet (R : σ → Trace N → σ → Prop) (T : TraceSet N) (S : Set σ) : Set σ :=
  {t | ∃ s ∈ S, ∃ tr ∈ T, R s tr t}

/-- Starts from which every trace of `T` can only end in `Q`. -/
def wlp (R : σ → Trace N → σ → Prop) (T : TraceSet N) (Q : Set σ) : Set σ :=
  {s | ∀ tr ∈ T, ∀ t, R s tr t → t ∈ Q}

/-- Traces that, from `s`, can only end in `Q`. -/
def traceWlp (R : σ → Trace N → σ → Prop) (s : σ) (Q : Set σ) : TraceSet N :=
  {tr | ∀ t, R s tr t → t ∈ Q}

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
