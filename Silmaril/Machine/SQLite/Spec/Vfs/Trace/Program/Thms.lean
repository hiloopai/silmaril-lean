module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Runs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Log
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Transport
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Sets

/-! # Traces of free VFS programs: theorems

Statements about `Free.Runs`, `Free.Prefix`, the replay interpreter, effect logging
and replay against deterministic state handlers. Proofs are in
`Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program`. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SqliteVfs

variable {N N' σ : Type} {α β : Type} {m : Type → Type}

/-! ## Dependent response matching -/

/-- An event answers an operation exactly when it is an occurrence of it. -/
theorem Event.respFor?_eq_some_iff [DecidableEq N] (e : Event N) (o : Op N) (r : o.Resp) :
    e.respFor? o = some r ↔ e = ⟨o, r⟩ :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.respFor?_eq_some_iff e o r

/-! ## The replay interpreter is sound and complete -/

theorem Free.replay_append [DecidableEq N] (p : Free N α) (t u : Trace N) :
    p.replay (t ++ u) = (p.replay t).bind fun q => q.replay u :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.replay_append p t u

/-- Complete semantics is replay to a finished program. -/
theorem Free.runs_iff_replay [DecidableEq N] (p : Free N α) (t : Trace N) (a : α) :
    p.Runs t a ↔ p.replay t = some (.pure a) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.runs_iff_replay p t a

theorem Free.runs_iff_complete? [DecidableEq N] (p : Free N α) (t : Trace N) (a : α) :
    p.Runs t a ↔ p.complete? t = some a :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.runs_iff_complete? p t a

/-- Prefix semantics is replay that has not failed. -/
theorem Free.prefix_iff_replay [DecidableEq N] (p : Free N α) (t : Trace N) :
    p.Prefix t ↔ (p.replay t).isSome :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.prefix_iff_replay p t

/-! ## Prefix versus complete semantics -/

theorem Free.Runs.prefix {p : Free N α} {t : Trace N} {a : α} (h : p.Runs t a) :
    p.Prefix t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Runs.prefix h

/-- Prefix traces are closed under taking prefixes. -/
theorem Free.Prefix.of_append {p : Free N α} {t u : Trace N} (h : p.Prefix (t ++ u)) :
    p.Prefix t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Prefix.of_append h

/-- A complete trace determines the return value. -/
theorem Free.Runs.functional {p : Free N α} {t : Trace N} {a b : α}
    (ha : p.Runs t a) (hb : p.Runs t b) : a = b :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Runs.functional ha hb

/-- A complete trace is maximal: it has no nonempty observable extension. -/
theorem Free.Runs.eq_nil_of_prefix_append {p : Free N α} {t u : Trace N} {a : α}
    (ha : p.Runs t a) (hu : p.Prefix (t ++ u)) : u = [] :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Runs.eq_nil_of_prefix_append ha hu

/-! ## Sequential composition -/

theorem Free.Runs.bind {p : Free N α} {f : α → Free N β} {t₁ t₂ : Trace N} {a : α} {b : β}
    (h₁ : p.Runs t₁ a) (h₂ : (f a).Runs t₂ b) : (p.bind f).Runs (t₁ ++ t₂) b :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Runs.bind h₁ h₂

theorem Free.runs_bind_iff (p : Free N α) (f : α → Free N β) (t : Trace N) (b : β) :
    (p.bind f).Runs t b ↔ ∃ t₁ t₂ a, t = t₁ ++ t₂ ∧ p.Runs t₁ a ∧ (f a).Runs t₂ b :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.runs_bind_iff p f t b

theorem Free.prefix_bind_iff (p : Free N α) (f : α → Free N β) (t : Trace N) :
    (p.bind f).Prefix t ↔
      p.Prefix t ∨ ∃ t₁ t₂ a, t = t₁ ++ t₂ ∧ p.Runs t₁ a ∧ (f a).Prefix t₂ :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.prefix_bind_iff p f t

/-! ## Trace sets of programs -/

theorem Free.complete_subset_prefixes (p : Free N α) : p.complete ⊆ p.prefixes :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.complete_subset_prefixes p

theorem Free.nil_mem_prefixes (p : Free N α) : [] ∈ p.prefixes :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.nil_mem_prefixes p

theorem Free.mem_prefixes_of_append {p : Free N α} {t u : Trace N}
    (h : t ++ u ∈ p.prefixes) : t ∈ p.prefixes :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.mem_prefixes_of_append h

theorem Free.complete_eq_iUnion (p : Free N α) : p.complete = ⋃ a, p.returning a :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.complete_eq_iUnion p

/-- Complete traces of `p >>= f` are the concatenations, over each intermediate
value `a`, of the traces where `p` returns `a` with those of `f a`. -/
theorem Free.returning_bind (p : Free N α) (f : α → Free N β) (b : β) :
    (p.bind f).returning b = ⋃ a, TraceSet.concat (p.returning a) ((f a).returning b) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.returning_bind p f b

theorem Free.prefixes_bind (p : Free N α) (f : α → Free N β) :
    (p.bind f).prefixes = p.prefixes ∪ ⋃ a, TraceSet.concat (p.returning a) (f a).prefixes :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.prefixes_bind p f

/-! ## Name transport (syntactic; no hypothesis on the name map) -/

theorem Free.Runs.mapName (f : N → N') {p : Free N α} {t : Trace N} {a : α}
    (h : p.Runs t a) : (p.mapName f).Runs (t.mapName f) a :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Runs.mapName f h

theorem Free.Prefix.mapName (f : N → N') {p : Free N α} {t : Trace N}
    (h : p.Prefix t) : (p.mapName f).Prefix (t.mapName f) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Prefix.mapName f h

theorem Free.runs_mapName_iff (f : N → N') (p : Free N α) (t' : Trace N') (a : α) :
    (p.mapName f).Runs t' a ↔ ∃ t, t' = t.mapName f ∧ p.Runs t a :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.runs_mapName_iff f p t' a

theorem Free.prefix_mapName_iff (f : N → N') (p : Free N α) (t' : Trace N') :
    (p.mapName f).Prefix t' ↔ ∃ t, t' = t.mapName f ∧ p.Prefix t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.prefix_mapName_iff f p t'

theorem Free.returning_mapName (f : N → N') (p : Free N α) (a : α) :
    (p.mapName f).returning a = TraceSet.image f (p.returning a) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.returning_mapName f p a

theorem Free.complete_mapName (f : N → N') (p : Free N α) :
    (p.mapName f).complete = TraceSet.image f p.complete :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.complete_mapName f p

theorem Free.prefixes_mapName (f : N → N') (p : Free N α) :
    (p.mapName f).prefixes = TraceSet.image f p.prefixes :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.prefixes_mapName f p

/-! ## Effect logging erases to `Free.fold` -/

/-- Forgetting the log of `foldTrace` is `Free.fold`. -/
theorem Free.fst_foldTrace [Monad m] [LawfulMonad m] (h : (o : Op N) → m o.Resp)
    (p : Free N α) : Prod.fst <$> p.foldTrace h = p.fold h :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.fst_foldTrace h p

/-- Folding with the logging handler appends the `foldTrace` log to the initial log. -/
theorem Free.run_fold_logHandler [Monad m] [LawfulMonad m] (h : (o : Op N) → m o.Resp)
    (p : Free N α) (log : Trace N) :
    (p.fold (logHandler h)).run log = (fun x => (x.1, log ++ x.2)) <$> p.foldTrace h :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.run_fold_logHandler h p log

/-- Discarding the log of the logging handler gives back `Free.fold h`. -/
theorem Free.run'_fold_logHandler [Monad m] [LawfulMonad m] (h : (o : Op N) → m o.Resp)
    (p : Free N α) (log : Trace N) : (p.fold (logHandler h)).run' log = p.fold h :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.run'_fold_logHandler h p log

/-- Transport of logged runs: no hypothesis on the name map. -/
theorem Free.foldTrace_mapName [Monad m] [LawfulMonad m] (f : N → N')
    (h : (o : Op N') → m o.Resp) (p : Free N α) :
    (p.mapName f).foldTrace h =
      (fun x => (x.1, x.2.mapName f)) <$> p.foldTrace (liftHandler f h) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.foldTrace_mapName f h p

/-! ## Deterministic replay: logged runs are exactly replays -/

/-- `storeHandler` is the step handler `storeStep` in `StateM`. -/
theorem storeHandler_eq_toStateM [DecidableEq N] :
    (storeHandler : (o : Op N) → StateM (Store N) o.Resp) = StepHandler.toStateM storeStep :=
  rfl

/-- Sound and complete: the logged run of `p` from `s` is `((a, t), s')` exactly when
`t` is a complete trace of `p` returning `a` and `t` replays from `s` to `s'`. -/
theorem Free.run_foldTrace_toStateM_iff (step : StepHandler N σ) (p : Free N α)
    (s : σ) (a : α) (t : Trace N) (s' : σ) :
    (p.foldTrace step.toStateM).run s = ((a, t), s') ↔
      p.Runs t a ∧ Trace.Replays step s t s' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.run_foldTrace_toStateM_iff step p s a t s'

/-- The existing unlogged `Free.fold` over a step handler, characterised by traces. -/
theorem Free.run_fold_toStateM_iff (step : StepHandler N σ) (p : Free N α)
    (s : σ) (a : α) (s' : σ) :
    (p.fold step.toStateM).run s = (a, s') ↔ ∃ t, p.Runs t a ∧ Trace.Replays step s t s' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.run_fold_toStateM_iff step p s a s'

/-- `Free.fold storeHandler`, characterised by traces replayed by `storeStep`. -/
theorem Free.run_fold_storeHandler_iff [DecidableEq N] (p : Free N α)
    (s : Store N) (a : α) (s' : Store N) :
    (p.fold storeHandler).run s = (a, s') ↔
      ∃ t, p.Runs t a ∧ Trace.Replays storeStep s t s' :=
  Free.run_fold_toStateM_iff storeStep p s a s'

theorem Trace.Replays.functional {step : StepHandler N σ} {s s₁ s₂ : σ} {t : Trace N}
    (h₁ : Trace.Replays step s t s₁) (h₂ : Trace.Replays step s t s₂) : s₁ = s₂ :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Replays.functional h₁ h₂

theorem Trace.replays_append_iff (step : StepHandler N σ) (s s'' : σ) (t u : Trace N) :
    Trace.Replays step s (t ++ u) s'' ↔
      ∃ s', Trace.Replays step s t s' ∧ Trace.Replays step s' u s'' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.replays_append_iff step s s'' t u

/-- A deterministic handler forces the responses: two replays from the same state
with the same operations are the same trace. -/
theorem Trace.Replays.eq_of_ops {step : StepHandler N σ} {s s₁ s₂ : σ} {t u : Trace N}
    (h₁ : Trace.Replays step s t s₁) (h₂ : Trace.Replays step s u s₂)
    (hops : t.map Event.op = u.map Event.op) : t = u :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Replays.eq_of_ops h₁ h₂ hops

/-! ## State correspondence under injective renaming -/

theorem Trace.replays_storeStep_mapName [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f) {s s₁ : Store N} {t : Trace N}
    (h : Trace.Replays storeStep s t s₁) (s' : Store N') (hc : Store.Corresponds f s s') :
    ∃ s₁', Trace.Replays storeStep s' (t.mapName f) s₁' ∧ Store.Corresponds f s₁ s₁' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.replays_storeStep_mapName f hf h s' hc

/-- Logged store runs commute with injective renaming: same result, renamed log,
corresponding final stores. -/
theorem Free.run_foldTrace_storeHandler_mapName [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f) (p : Free N α) {s s₁ : Store N} {a : α}
    {t : Trace N} (h : (p.foldTrace storeHandler).run s = ((a, t), s₁))
    (s' : Store N') (hc : Store.Corresponds f s s') :
    ∃ s₁', ((p.mapName f).foldTrace storeHandler).run s' = ((a, t.mapName f), s₁') ∧
      Store.Corresponds f s₁ s₁' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.run_foldTrace_storeHandler_mapName
    f hf p h s' hc

end Silmaril.Machine.SQLite.Spec.Vfs
