module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Compose

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Relation
open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N α : Type}

theorem rtg_gate_end {I : σ → Prop} {r : σ → σ → Prop} {a b : σ}
    (ha : I a) (h : ReflTransGen (Gate I r) a b) : I b := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2

theorem run_gate_end {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (hs : I s)
    (h : Run (Gate I env) (step.gate I) s tr t) : I t := by
  obtain ⟨a, hsa, hr⟩ := h
  have ha := rtg_gate_end hs hsa
  clear hsa hs
  induction tr generalizing a with
  | nil => cases hr; exact ha
  | cons e es ih =>
    obtain ⟨b, ⟨x, hx, hxb⟩, hr⟩ := hr
    exact ih b hr (rtg_gate_end hx.2 hxb)

theorem throughout_end {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Throughout I env step s tr t) : I t :=
  run_gate_end h.1 h.2

theorem throughout_run {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Throughout I env step s tr t) :
    Run env step s tr t :=
  run_mono (fun _ _ h => h.1) (fun _ _ _ h => h.1) h.2

theorem throughout_append (I : σ → Prop) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (u v : Trace N) (t : σ) :
    Throughout I env step s (u ++ v) t ↔
      ∃ m, Throughout I env step s u m ∧ Throughout I env step m v t := by
  unfold Throughout
  rw [run_append]
  constructor
  · rintro ⟨hs, m, hu, hv⟩
    exact ⟨m, ⟨hs, hu⟩, run_gate_end hs hu, hv⟩
  · rintro ⟨m, ⟨hs, hu⟩, _, hv⟩
    exact ⟨hs, m, hu, hv⟩

theorem rtg_gate_of_preserved {I : σ → Prop} {env : σ → σ → Prop}
    (henv : ∀ a b, I a → env a b → I b) {a b : σ} (ha : I a)
    (h : ReflTransGen env a b) : ReflTransGen (Gate I env) a b ∧ I b := by
  induction h with
  | refl => exact ⟨.refl, ha⟩
  | tail _ hbc ih =>
    have hc := henv _ _ ih.2 hbc
    exact ⟨ih.1.tail ⟨hbc, hc⟩, hc⟩

theorem throughout_of_preserved {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {tr : Trace N} (henv : ∀ a b, I a → env a b → I b)
    (hstep : ∀ a e b, e ∈ tr → I a → step a e b → I b)
    {s t : σ} (hs : I s) (h : Run env step s tr t) : Throughout I env step s tr t := by
  refine ⟨hs, ?_⟩
  obtain ⟨a, hsa, hr⟩ := h
  obtain ⟨hsa', ha⟩ := rtg_gate_of_preserved henv hs hsa
  refine ⟨a, hsa', ?_⟩
  clear hsa hsa' hs
  induction tr generalizing a with
  | nil => exact hr
  | cons e es ih =>
    obtain ⟨b, ⟨x, hx, hxb⟩, hr⟩ := hr
    have hxI := hstep _ _ _ (List.mem_cons_self ..) ha hx
    obtain ⟨hxb', hb⟩ := rtg_gate_of_preserved henv hxI hxb
    exact ⟨b, ⟨x, ⟨hx, hxI⟩, hxb'⟩,
      ih (fun a e b he => hstep a e b (List.mem_cons_of_mem _ he)) b hr hb⟩

theorem throughout_mono_pred {I J : σ → Prop} (hIJ : ∀ x, I x → J x)
    {env : σ → σ → Prop} {step : Step σ N} {s : σ} {tr : Trace N} {t : σ}
    (h : Throughout I env step s tr t) : Throughout J env step s tr t :=
  ⟨hIJ _ h.1, run_mono (fun _ _ h => ⟨h.1, hIJ _ h.2⟩) (fun _ _ _ h => ⟨h.1, hIJ _ h.2⟩) h.2⟩

theorem atStart_append (I : σ → Prop) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (u v : Trace N) (t : σ) :
    AtStart I env step s (u ++ v) t ↔
      ∃ m, AtStart I env step s u m ∧ Run env step m v t := by
  unfold AtStart
  rw [run_append]
  constructor
  · rintro ⟨hs, m, hu, hv⟩
    exact ⟨m, ⟨hs, hu⟩, hv⟩
  · rintro ⟨m, ⟨hs, hu⟩, hv⟩
    exact ⟨hs, m, hu, hv⟩

theorem atStartEnd_append_of {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s m t : σ} {u v : Trace N} (hu : AtStartEnd I env step s u m)
    (hv : AtStartEnd I env step m v t) : AtStartEnd I env step s (u ++ v) t :=
  ⟨hu.1, (run_append env step s u v t).2 ⟨m, hu.2.1, hv.2.1⟩, hv.2.2⟩

theorem atStartEnd_of_throughout {I : σ → Prop} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Throughout I env step s tr t) :
    AtStartEnd I env step s tr t :=
  ⟨h.1, throughout_run h, throughout_end h⟩

theorem frozen_end {view : σ → α} {env : σ → σ → Prop} {step : Step σ N}
    {s : σ} {tr : Trace N} {t : σ} (h : Frozen view env step s tr t) : view t = view s :=
  throughout_end (I := fun x => view x = view s) h

theorem frozen_append (view : σ → α) (env : σ → σ → Prop) (step : Step σ N)
    (s : σ) (u v : Trace N) (t : σ) :
    Frozen view env step s (u ++ v) t ↔
      ∃ m, Frozen view env step s u m ∧ Frozen view env step m v t := by
  unfold Frozen
  rw [throughout_append]
  constructor
  · rintro ⟨m, hu, hv⟩
    have hm : view m = view s := throughout_end (I := fun x => view x = view s) hu
    refine ⟨m, hu, ?_⟩
    simpa only [hm] using hv
  · rintro ⟨m, hu, hv⟩
    have hm : view m = view s := throughout_end (I := fun x => view x = view s) hu
    refine ⟨m, hu, ?_⟩
    simpa only [hm] using hv

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
