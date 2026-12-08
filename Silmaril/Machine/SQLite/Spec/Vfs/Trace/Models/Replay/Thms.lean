module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Compose
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Transport

@[expose] public section

/-! # Laws of closed and open replay

The empty trace is the identity (closed) or the ambient closure `env*` (open), and
appending traces is relational composition through an existential midpoint. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

open Relation

variable {σ τ N : Type}

/-! ## Closed replay -/

theorem replay_nil (step : Step σ N) (s t : σ) : Replay step s [] t ↔ s = t := Iff.rfl

theorem replay_cons (step : Step σ N) (s : σ) (e : Event N) (es : Trace N) (t : σ) :
    Replay step s (e :: es) t ↔ ∃ m, step s e m ∧ Replay step m es t := Iff.rfl

/-- Appending traces composes their replays through some midpoint. -/
theorem replay_append (step : Step σ N) (s : σ) (u v : Trace N) (t : σ) :
    Replay step s (u ++ v) t ↔ ∃ m, Replay step s u m ∧ Replay step m v t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_append step s u v t

theorem replay_compositional (step : Step σ N) : Compositional (Replay step) Eq :=
  ⟨replay_nil step, replay_append step⟩

theorem replay_mono {step step' : Step σ N} (h : ∀ s e t, step s e t → step' s e t)
    {s : σ} {tr : Trace N} {t : σ} : Replay step s tr t → Replay step' s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_mono h

/-- A functional interpreter has at most one end for each start and trace. -/
theorem replay_ofFun_unique (f : σ → (o : Op N) → o.Resp × σ) {s : σ} {tr : Trace N}
    {t t' : σ} : Replay (Step.ofFun f) s tr t → Replay (Step.ofFun f) s tr t' → t = t' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_ofFun_unique f

/-- `storeRel` accepts an event exactly when `storeStep` produces its typed reply. -/
theorem storeRel_iff [DecidableEq N] (s : Store N) (e : Event N) (t : Store N) :
    storeRel s e t ↔ storeStep s e.op = (e.response, t) := Iff.rfl

theorem replay_storeRel_unique [DecidableEq N] {s : Store N} {tr : Trace N} {t t' : Store N} :
    Replay storeRel s tr t → Replay storeRel s tr t' → t = t' :=
  replay_ofFun_unique storeStep

/-- Transport of replay along a state map that commutes with the step relations. -/
theorem replay_map {stepσ : Step σ N} {stepτ : Step τ N} (h : σ → τ)
    (hstep : ∀ a e y, stepτ (h a) e y ↔ ∃ b, stepσ a e b ∧ y = h b)
    (a : σ) (tr : Trace N) (y : τ) :
    Replay stepτ (h a) tr y ↔ ∃ b, Replay stepσ a tr b ∧ y = h b :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_map h hstep a tr y

/-- A state map that commutes with two functional interpreters commutes with their
step relations. -/
theorem ofFun_map (f : σ → (o : Op N) → o.Resp × σ) (g : τ → (o : Op N) → o.Resp × τ)
    (h : σ → τ) (hfg : ∀ a o, g (h a) o = ((f a o).1, h (f a o).2))
    (a : σ) (e : Event N) (y : τ) :
    Step.ofFun g (h a) e y ↔ ∃ b, Step.ofFun f a e b ∧ y = h b :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.ofFun_map f g h hfg a e y

/-- Name transport (reusing the #9716 store simulations): along an injective name map,
a store replay of a trace becomes a replay of the renamed trace from any
corresponding store, with the same typed replies and corresponding ends. -/
theorem replay_storeRel_mapName {N' : Type} [DecidableEq N] [DecidableEq N'] (f : N → N')
    (hf : Function.Injective f) {s : Store N} {s' : Store N'} (hc : Store.Corresponds f s s')
    {tr : Trace N} {t : Store N} (h : Replay storeRel s tr t) :
    ∃ t', Replay storeRel s' (Trace.mapName f tr) t' ∧ Store.Corresponds f t t' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_storeRel_mapName f hf hc h

/-! ## Open replay with ambient gaps -/

theorem run_nil (env : σ → σ → Prop) (step : Step σ N) (s t : σ) :
    Run env step s [] t ↔ ReflTransGen env s t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.run_nil env step s t

/-- Appending traces composes open runs; the gap after `u` and the gap before `v`
merge by transitivity of `env*` (the cut law). -/
theorem run_append (env : σ → σ → Prop) (step : Step σ N) (s : σ) (u v : Trace N) (t : σ) :
    Run env step s (u ++ v) t ↔ ∃ m, Run env step s u m ∧ Run env step m v t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.run_append env step s u v t

theorem run_compositional (env : σ → σ → Prop) (step : Step σ N) :
    Compositional (Run env step) (ReflTransGen env) :=
  ⟨run_nil env step, run_append env step⟩

theorem run_gap_left (env : σ → σ → Prop) (step : Step σ N) {s m : σ} {tr : Trace N} {t : σ}
    (hg : ReflTransGen env s m) (h : Run env step m tr t) : Run env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.run_gap_left env step hg h

theorem run_gap_right (env : σ → σ → Prop) (step : Step σ N) {s : σ} {tr : Trace N} {m c : σ}
    (h : Run env step s tr m) (hg : ReflTransGen env m c) : Run env step s tr c :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.run_gap_right env step h hg

theorem run_mono {env env' : σ → σ → Prop} {step step' : Step σ N}
    (henv : ∀ a b, env a b → env' a b) (hstep : ∀ s e t, step s e t → step' s e t)
    {s : σ} {tr : Trace N} {t : σ} : Run env step s tr t → Run env' step' s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.run_mono henv hstep

/-- With no ambient transitions, open replay is closed replay. -/
theorem run_bot (step : Step σ N) (s : σ) (tr : Trace N) (t : σ) :
    Run (fun _ _ => False) step s tr t ↔ Replay step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.run_bot step s tr t

/-- Any ambient relation accepts every closed replay: a log can never refute the
presence of ambient transitions. -/
theorem replay_le_run (env : σ → σ → Prop) (step : Step σ N) {s : σ} {tr : Trace N} {t : σ}
    (h : Replay step s tr t) : Run env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_le_run env step h

/-! ## Starting compatibility -/

theorem compatible_append {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (s : σ) (u v : Trace N) :
    Compatible R s (u ++ v) ↔ ∃ m, R s u m ∧ Compatible R m v :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.compatible_append hR s u v

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
