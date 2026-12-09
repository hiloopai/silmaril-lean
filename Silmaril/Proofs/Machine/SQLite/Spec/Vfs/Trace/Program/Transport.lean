module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Defs
import Silmaril.Machine.SQLite.Spec.Vfs.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Log

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N N' : Type} {α : Type} {m : Type → Type}

/-! ## Syntactic transport of trace derivations

No hypothesis on the name map is needed: renaming a program renames its complete
and prefix traces, and every trace of a renamed program is a renamed trace. -/

theorem Runs.mapName (f : N → N') {p : Free N α} {t : Trace N} {a : α}
    (h : p.Runs t a) : (p.mapName f).Runs (t.mapName f) a := by
  induction h with
  | pure a => exact .pure a
  | @op o k r t a _ ih => cases o <;> exact .op ih

theorem Prefix.mapName (f : N → N') {p : Free N α} {t : Trace N}
    (h : p.Prefix t) : (p.mapName f).Prefix (t.mapName f) := by
  induction h with
  | nil p => exact .nil _
  | @op o k r t _ ih => cases o <;> exact .op ih

theorem runs_mapName_iff (f : N → N') (p : Free N α) (t' : Trace N') (a : α) :
    (p.mapName f).Runs t' a ↔ ∃ t, t' = t.mapName f ∧ p.Runs t a := by
  constructor
  · intro h
    induction p generalizing t' with
    | pure b => cases h; exact ⟨[], rfl, .pure a⟩
    | op o k ih =>
      cases o <;>
      · cases h with
        | op h =>
          obtain ⟨t, rfl, ht⟩ := ih _ _ h
          exact ⟨_ :: t, rfl, .op ht⟩
  · rintro ⟨t, rfl, h⟩
    exact Runs.mapName f h

theorem prefix_mapName_iff (f : N → N') (p : Free N α) (t' : Trace N') :
    (p.mapName f).Prefix t' ↔ ∃ t, t' = t.mapName f ∧ p.Prefix t := by
  constructor
  · intro h
    induction p generalizing t' with
    | pure b => cases h; exact ⟨[], rfl, .nil _⟩
    | op o k ih =>
      cases o <;>
      · cases h with
        | nil => exact ⟨[], rfl, .nil _⟩
        | op h =>
          obtain ⟨t, rfl, ht⟩ := ih _ _ h
          exact ⟨_ :: t, rfl, .op ht⟩
  · rintro ⟨t, rfl, h⟩
    exact Prefix.mapName f h

/-! ## Transport of logged runs -/

private theorem foldTrace_mapName_step [Monad m] [LawfulMonad m] (f : N → N') {R : Type}
    (x : m R) (g₁ : R → m (α × Trace N')) (g₂ : R → m (α × Trace N))
    (e₁ : R → Event N') (e₂ : R → Event N)
    (hg : ∀ r, g₁ r = (fun y => (y.1, Trace.mapName f y.2)) <$> g₂ r)
    (he : ∀ r, e₁ r = (e₂ r).mapName f) :
    (x >>= fun r => g₁ r >>= fun y => Pure.pure (y.1, e₁ r :: y.2)) =
      (fun y => (y.1, Trace.mapName f y.2)) <$>
        (x >>= fun r => g₂ r >>= fun y => Pure.pure (y.1, e₂ r :: y.2)) := by
  simp [hg, he, Trace.mapName]

/-- Logging a renamed program through `h` is logging the original program through
the lifted handler and renaming the log. No hypothesis on the name map. -/
theorem foldTrace_mapName [Monad m] [LawfulMonad m] (f : N → N')
    (h : (o : Op N') → m o.Resp) (p : Free N α) :
    (p.mapName f).foldTrace h =
      (fun x => (x.1, x.2.mapName f)) <$> p.foldTrace (liftHandler f h) := by
  induction p with
  | pure a => simp [Free.mapName, Free.foldTrace, Trace.mapName]
  | op o k ih =>
    cases o <;> exact foldTrace_mapName_step f _ _ _ _ _ ih (fun _ => rfl)

/-! ## State correspondence under injective renaming -/

/-- A replay against a store is matched, step by step, by the replay of the renamed
trace against any corresponding store, when the renaming is injective. -/
theorem replays_storeStep_mapName [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f) {s s₁ : Store N} {t : Trace N}
    (h : Trace.Replays storeStep s t s₁) (s' : Store N') (hc : Store.Corresponds f s s') :
    ∃ s₁', Trace.Replays storeStep s' (t.mapName f) s₁' ∧ Store.Corresponds f s₁ s₁' := by
  induction h generalizing s' with
  | nil s => exact ⟨s', .nil s', hc⟩
  | @cons s s₁ o r t hr _ ih =>
    cases o with
    | read n p off cnt =>
      obtain ⟨he, hc'⟩ := storeStep_read_sim f hf n p off cnt s s' hc
      obtain ⟨s₁', h', hc₁⟩ := ih _ hc'
      exact ⟨s₁', .cons (he.trans hr) h', hc₁⟩
    | write n p off d =>
      obtain ⟨he, hc'⟩ := storeStep_write_sim f hf n p off d s s' hc
      obtain ⟨s₁', h', hc₁⟩ := ih _ hc'
      exact ⟨s₁', .cons (he.trans hr) h', hc₁⟩
    | fileSize n p =>
      obtain ⟨he, hc'⟩ := storeStep_fileSize_sim f hf n p s s' hc
      obtain ⟨s₁', h', hc₁⟩ := ih _ hc'
      exact ⟨s₁', .cons (he.trans hr) h', hc₁⟩

/-- End to end: running a program against a store and logging it, versus running the
renamed program against a corresponding store. The result is the same, the log is the
renamed log, and the final stores still correspond. -/
theorem run_foldTrace_storeHandler_mapName [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f) (p : Free N α) {s s₁ : Store N} {a : α}
    {t : Trace N} (h : (p.foldTrace storeHandler).run s = ((a, t), s₁))
    (s' : Store N') (hc : Store.Corresponds f s s') :
    ∃ s₁', ((p.mapName f).foldTrace storeHandler).run s' = ((a, t.mapName f), s₁') ∧
      Store.Corresponds f s₁ s₁' := by
  obtain ⟨hr, hp⟩ := (run_foldTrace_toStateM_iff storeStep p s a t s₁).mp h
  obtain ⟨s₁', hp', hc₁⟩ := replays_storeStep_mapName f hf hp s' hc
  exact ⟨s₁', (run_foldTrace_toStateM_iff storeStep _ s' a _ s₁').mpr ⟨Runs.mapName f hr, hp'⟩,
    hc₁⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program
