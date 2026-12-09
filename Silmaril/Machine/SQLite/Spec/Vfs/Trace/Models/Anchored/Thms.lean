module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Laws

@[expose] public section

/-! # Append laws for start, start-end and throughout readings

`Throughout` and `Frozen` are exactly compositional. `AtStart` composes with an
unconstrained suffix. `AtStartEnd` only composes in one direction: a midpoint need
not satisfy the predicate (`Checks` gives a change-and-restore counterexample). -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

open Relation

variable {σ N α : Type}

theorem throughout_end {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Throughout I env step s tr t) : I t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.throughout_end h

theorem throughout_run {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Throughout I env step s tr t) : Run env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.throughout_run h

theorem throughout_append (I : σ → Prop) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (u v : Trace N) (t : σ) :
    Throughout I env step s (u ++ v) t ↔
      ∃ m, Throughout I env step s u m ∧ Throughout I env step m v t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.throughout_append I env step s u v t

/-- If `I` is preserved by every ambient transition and by every model step of the
logged events, every run from an `I`-state is a `Throughout I` run. -/
theorem throughout_of_preserved {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {tr : Trace N} (henv : ∀ a b, I a → env a b → I b)
    (hstep : ∀ a e b, e ∈ tr → I a → step a e b → I b)
    {s t : σ} (hs : I s) (h : Run env step s tr t) : Throughout I env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.throughout_of_preserved henv hstep hs h

theorem throughout_mono_pred {I J : σ → Prop} (hIJ : ∀ x, I x → J x)
    {env : σ → σ → Prop} {step : Step σ N} {s : σ} {tr : Trace N} {t : σ}
    (h : Throughout I env step s tr t) : Throughout J env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.throughout_mono_pred hIJ h

theorem atStart_append (I : σ → Prop) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (u v : Trace N) (t : σ) :
    AtStart I env step s (u ++ v) t ↔ ∃ m, AtStart I env step s u m ∧ Run env step m v t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.atStart_append I env step s u v t

theorem atStartEnd_append_of {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s m t : σ} {u v : Trace N} (hu : AtStartEnd I env step s u m)
    (hv : AtStartEnd I env step m v t) : AtStartEnd I env step s (u ++ v) t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.atStartEnd_append_of hu hv

theorem atStartEnd_of_throughout {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Throughout I env step s tr t) :
    AtStartEnd I env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.atStartEnd_of_throughout h

theorem frozen_end {view : σ → α} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Frozen view env step s tr t) : view t = view s :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.frozen_end h

theorem frozen_append (view : σ → α) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (u v : Trace N) (t : σ) :
    Frozen view env step s (u ++ v) t ↔
      ∃ m, Frozen view env step s u m ∧ Frozen view env step m v t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.frozen_append view env step s u v t

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
