module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Models
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Futex.Protocol

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex.Proofs

open Silmaril.X86.MemoryModel.Tso (Mem)
open Control (Tick Program)
open Cslib (LTS)

variable {T : Type} [DecidableEq T] {a : Addr} {t u : T}

-- Track a particular outstanding call without assuming that other
-- threads stop, that the word stays equal, or that no other wake runs.
private def Keeps (before after : Status) : Prop :=
  before = .idle ∨ after = before ∨ ∃ a, before = .pending a ∧ after = .selected a

private theorem Keeps.trans {p q r : Status} (h : Keeps p q) (k : Keeps q r) : Keeps p r := by
  rcases h with h | rfl | ⟨a, rfl, rfl⟩
  · exact .inl h
  · exact k
  · rcases k with h | rfl | ⟨_, h, _⟩
    · cases h
    · exact .inr (.inr ⟨a, rfl, rfl⟩)
    · cases h

private theorem step_keeps {m : Mem} {w v : Slots T} {e : Event T}
    (h : Step m w e v) (no : ∀ b why, e ≠ .resume t b why) : Keeps (w t) (v t) := by
  cases e with
  | wait u a x r =>
    cases r with
    | mismatch => exact .inr (.inl (congrFun h.2.2 t))
    | pending =>
      by_cases eq : t = u
      · exact .inl (eq.symm ▸ h.1)
      · exact .inr (.inl (by rw [h.2.2, Function.update_of_ne eq]))
  | wake u a n k =>
    obtain ⟨_, us, ok, _, rfl⟩ := h
    by_cases mem : t ∈ us
    · exact .inr (.inr ⟨a, ok.eligible t mem, by simp [select, mem]⟩)
    · exact .inr (.inl (by simp [select, mem]))
  | resume u a why =>
    have ne : t ≠ u := fun eq => no a why (by rw [eq])
    cases why <;> exact .inr (.inl (by rw [h.2, Function.update_of_ne ne]))

variable {I : Interface.{0, 0}} {E Q : Type}
    {M : Extension.Model I T E} {shared : M.State → Mem}
    {P : Program (Extension.sum I interface) T Q}
    {s v w y : Q × (M.State × Slots T)} {zs : List (Tick T (E ⊕ Event T))}

theorem run_extra {e : Event T} :
    (run M shared P).Tr s (.effect t (.inr e)) v ↔
      ∃ c r, P.issue s.1 t (.inr c) r v.1 ∧ handler shared t c r e s.2 v.2 := by
  constructor
  · rintro ⟨⟨c, r, hp, hc⟩, _⟩
    cases c with
    | inl _ => exact False.elim hc
    | inr c => exact ⟨c, r, hp, hc⟩
  · rintro ⟨c, r, hp, hc⟩
    exact ⟨⟨.inr c, r, hp, hc⟩, trivial⟩

theorem blocked_effect {e : E ⊕ Event T} (blocked : ¬ enabled t s.2)
    (h : (run M shared P).Tr s (.effect t e) v) :
    ∃ b why, e = .inr (.resume t b why) := by
  cases e with
  | inl e =>
    obtain ⟨⟨c, r, _, hc⟩, _⟩ := h
    cases c with
    | inl _ => exact (blocked hc.1).elim
    | inr _ => exact False.elim hc
  | inr e =>
    obtain ⟨c, r, _, obs, step, _⟩ := run_extra.mp h
    cases obs with
    | wait a x res => cases res <;> exact (blocked step.1).elim
    | wake => exact (blocked step.1).elim
    | resume b why => exact ⟨b, why, rfl⟩

private theorem keeps (h : (run M shared P).MTr s zs v)
    (no : ∀ b why, .inr (.resume t b why) ∉ Visible.events zs) :
    Keeps (s.2.2 t) (v.2.2 t) := by
  induction zs generalizing s with
  | nil =>
    rw [LTS.MTr.nil_eq _ h]
    exact .inr (.inl rfl)
  | cons z zs ih =>
    obtain ⟨w, hz, rest⟩ := LTS.MTr.cons_iff.mp h
    cases z with
    | silent _ =>
      rw [hz.1.2]
      exact ih rest no
    | env =>
      rw [hz.1.2.2]
      exact ih rest no
    | effect u e =>
      have tail := ih rest (fun b why mem => no b why (List.mem_cons_of_mem _ mem))
      cases e with
      | inl e =>
        obtain ⟨⟨c, _, _, hh⟩, _⟩ := hz
        cases c with
        | inr _ => exact False.elim hh
        | inl _ => rw [hh.2.2]; exact tail
      | inr e =>
        obtain ⟨_, _, _, _, step, _⟩ := run_extra.mp hz
        apply Keeps.trans _ tail
        exact step_keeps step (fun b why eq => no b why (by simp [Visible.events, eq]))

theorem selected_persists (h : (run M shared P).MTr s zs v)
    (no : ∀ b why, .inr (.resume t b why) ∉ Visible.events zs)
    (hs : s.2.2 t = .selected a) : v.2.2 t = .selected a := by
  have k := keeps h no
  simpa [Keeps, hs] using k

theorem no_lost_wake {x : Word} {n k : Nat}
    (wait : (run M shared P).Tr s (.effect t (.inr (.wait t a x .pending))) v)
    (between : (run M shared P).MTr v zs w)
    (no : ∀ b why, .inr (.resume t b why) ∉ Visible.events zs)
    (wake : (run M shared P).Tr w (.effect u (.inr (.wake u a n k))) y)
    (pool : Finset T) (cover : ∀ i, w.2.2 i = .pending a → i ∈ pool) (fits : pool.card ≤ n) :
    y.2.2 t = .selected a := by
  obtain ⟨_, _, _, _, reg, _⟩ := run_extra.mp wait
  obtain ⟨_, _, _, _, notify, _⟩ := run_extra.mp wake
  have hv := (wait_eq reg reg.2.1).2
  have hk := keeps between no
  rw [hv] at hk
  rcases hk with bad | pending | ⟨b, eq, ready⟩
  · cases bad
  · exact wake_cover notify pending pool cover fits
  · cases eq
    exact (wake_frame notify (by simp [ready])).trans ready

end Silmaril.Machine.MemInterface.V2.Sail.Futex.Proofs
