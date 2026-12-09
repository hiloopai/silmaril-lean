module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Relation
open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

theorem replay_append (step : Step σ N) (s : σ) (u v : Trace N) (t : σ) :
    Replay step s (u ++ v) t ↔ ∃ m, Replay step s u m ∧ Replay step m v t := by
  induction u generalizing s with
  | nil => simp [Replay]
  | cons e es ih =>
    simp only [List.cons_append, Replay, ih]
    constructor
    · rintro ⟨a, hs, m, hu, hv⟩
      exact ⟨m, ⟨a, hs, hu⟩, hv⟩
    · rintro ⟨m, ⟨a, hs, hu⟩, hv⟩
      exact ⟨a, hs, m, hu, hv⟩

theorem replay_mono {step step' : Step σ N} (h : ∀ s e t, step s e t → step' s e t)
    {s : σ} {tr : Trace N} {t : σ} : Replay step s tr t → Replay step' s tr t := by
  induction tr generalizing s with
  | nil => exact id
  | cons e es ih =>
    rintro ⟨m, hs, hr⟩
    exact ⟨m, h _ _ _ hs, ih hr⟩

theorem replay_ofFun_unique (f : σ → (o : Op N) → o.Resp × σ) {s : σ} {tr : Trace N}
    {t t' : σ} : Replay (Step.ofFun f) s tr t → Replay (Step.ofFun f) s tr t' → t = t' := by
  induction tr generalizing s with
  | nil => rintro rfl rfl; rfl
  | cons e es ih =>
    rintro ⟨m, hm, hr⟩ ⟨m', hm', hr'⟩
    have : m = m' := by
      have := hm.symm.trans hm'
      exact (Prod.mk.inj this).2
    subst this
    exact ih hr hr'

/-- A trailing gap can be absorbed into the last event's gap (cut law). -/
theorem replay_thenGap_extend (env : σ → σ → Prop) (step : Step σ N) {a : σ} {tr : Trace N}
    {m c : σ} (h : Replay (step.thenGap env) a tr m) (hg : ReflTransGen env m c) :
    ReflTransGen env a c ∧ tr = [] ∨ Replay (step.thenGap env) a tr c := by
  induction tr generalizing a with
  | nil =>
    cases h
    exact Or.inl ⟨hg, rfl⟩
  | cons e es ih =>
    obtain ⟨b, ⟨x, hx, hxb⟩, hr⟩ := h
    right
    rcases ih hr with ⟨hbc, rfl⟩ | hr'
    · exact ⟨c, ⟨x, hx, hxb.trans hbc⟩, rfl⟩
    · exact ⟨b, ⟨x, hx, hxb⟩, hr'⟩

theorem run_gap_right (env : σ → σ → Prop) (step : Step σ N) {s : σ} {tr : Trace N}
    {m c : σ} (h : Run env step s tr m) (hg : ReflTransGen env m c) : Run env step s tr c := by
  obtain ⟨a, hsa, hr⟩ := h
  rcases replay_thenGap_extend env step hr hg with ⟨hac, rfl⟩ | hr'
  · exact ⟨c, hsa.trans hac, rfl⟩
  · exact ⟨a, hsa, hr'⟩

theorem run_gap_left (env : σ → σ → Prop) (step : Step σ N) {s m : σ} {tr : Trace N}
    {t : σ} (hg : ReflTransGen env s m) (h : Run env step m tr t) : Run env step s tr t := by
  obtain ⟨a, hma, hr⟩ := h
  exact ⟨a, hg.trans hma, hr⟩

theorem run_nil (env : σ → σ → Prop) (step : Step σ N) (s t : σ) :
    Run env step s [] t ↔ ReflTransGen env s t := by
  constructor
  · rintro ⟨a, h, rfl⟩
    exact h
  · intro h
    exact ⟨t, h, rfl⟩

theorem run_append (env : σ → σ → Prop) (step : Step σ N) (s : σ) (u v : Trace N) (t : σ) :
    Run env step s (u ++ v) t ↔ ∃ m, Run env step s u m ∧ Run env step m v t := by
  constructor
  · rintro ⟨a, hsa, hr⟩
    obtain ⟨m, hu, hv⟩ := (replay_append _ a u v t).1 hr
    exact ⟨m, ⟨a, hsa, hu⟩, ⟨m, .refl, hv⟩⟩
  · rintro ⟨m, hu, ⟨c, hmc, hv⟩⟩
    obtain ⟨a, hsa, hu'⟩ := run_gap_right env step hu hmc
    exact ⟨a, hsa, (replay_append _ a u v t).2 ⟨c, hu', hv⟩⟩

theorem run_mono {env env' : σ → σ → Prop} {step step' : Step σ N}
    (henv : ∀ a b, env a b → env' a b) (hstep : ∀ s e t, step s e t → step' s e t)
    {s : σ} {tr : Trace N} {t : σ} : Run env step s tr t → Run env' step' s tr t := by
  rintro ⟨a, hsa, hr⟩
  refine ⟨a, ReflTransGen.mono henv _ _ hsa, replay_mono ?_ hr⟩
  rintro x e y ⟨z, hz, hzy⟩
  exact ⟨z, hstep _ _ _ hz, ReflTransGen.mono henv _ _ hzy⟩

theorem run_bot (step : Step σ N) (s : σ) (tr : Trace N) (t : σ) :
    Run (fun _ _ => False) step s tr t ↔ Replay step s tr t := by
  have hrt : ∀ {a b : σ}, ReflTransGen (fun _ _ => False) a b → a = b := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ h _ => exact h.elim
  constructor
  · rintro ⟨a, hsa, hr⟩
    cases hrt hsa
    refine replay_mono ?_ hr
    rintro x e y ⟨z, hz, hzy⟩
    cases hrt hzy
    exact hz
  · intro h
    refine ⟨s, .refl, replay_mono ?_ h⟩
    intro x e y hy
    exact ⟨y, hy, .refl⟩

theorem replay_le_run (env : σ → σ → Prop) (step : Step σ N) {s : σ} {tr : Trace N} {t : σ}
    (h : Replay step s tr t) : Run env step s tr t :=
  run_mono (fun _ _ h => h.elim) (fun _ _ _ h => h) ((run_bot step s tr t).2 h)

theorem compatible_append {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (s : σ) (u v : Trace N) :
    Compatible R s (u ++ v) ↔ ∃ m, R s u m ∧ Compatible R m v := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨m, hu, hv⟩ := (hR.append s u v t).1 ht
    exact ⟨m, hu, t, hv⟩
  · rintro ⟨m, hu, t, hv⟩
    exact ⟨t, (hR.append s u v t).2 ⟨m, hu, hv⟩⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

theorem replay_map {σ τ N : Type} {stepσ : Step σ N} {stepτ : Step τ N} (h : σ → τ)
    (hstep : ∀ a e y, stepτ (h a) e y ↔ ∃ b, stepσ a e b ∧ y = h b)
    (a : σ) (tr : Trace N) (y : τ) :
    Replay stepτ (h a) tr y ↔ ∃ b, Replay stepσ a tr b ∧ y = h b := by
  induction tr generalizing a with
  | nil =>
    constructor
    · intro hy
      exact ⟨a, rfl, hy.symm⟩
    · rintro ⟨b, rfl, rfl⟩
      rfl
  | cons e es ih =>
    constructor
    · rintro ⟨m, hm, hr⟩
      obtain ⟨b, hb, rfl⟩ := (hstep a e m).1 hm
      obtain ⟨c, hc, rfl⟩ := (ih b).1 hr
      exact ⟨c, ⟨b, hb, hc⟩, rfl⟩
    · rintro ⟨c, ⟨b, hb, hc⟩, rfl⟩
      exact ⟨h b, (hstep a e (h b)).2 ⟨b, hb, rfl⟩, (ih b).2 ⟨c, hc, rfl⟩⟩

theorem ofFun_map {σ τ N : Type} (f : σ → (o : Op N) → o.Resp × σ)
    (g : τ → (o : Op N) → o.Resp × τ) (h : σ → τ)
    (hfg : ∀ a o, g (h a) o = ((f a o).1, h (f a o).2)) (a : σ) (e : Event N) (y : τ) :
    Step.ofFun g (h a) e y ↔ ∃ b, Step.ofFun f a e b ∧ y = h b := by
  simp only [Step.ofFun, hfg]
  constructor
  · intro hy
    refine ⟨(f a e.op).2, ?_, (congrArg Prod.snd hy).symm⟩
    have h1 : (f a e.op).1 = e.response := congrArg Prod.fst hy
    exact Prod.ext h1 rfl
  · rintro ⟨b, hb, rfl⟩
    rw [hb]

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
