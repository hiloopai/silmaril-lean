module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Scheduler

/-! Finite and infinite runs of Neel Krishnaswami's physical RA scheduler. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV CASViewRefinement
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {l : A} {k : ℕ} {c c' d d' : Config A X} {m n p q : Mem A} {B : Finset A}

private theorem now (safe : ¬ RPoolFaults (Atomic.mach A) c m) :
    ¬ RPoolFault (Atomic.mach A) c m :=
  fun fault => safe ⟨_, _, .refl .., fault⟩

private theorem after (safe : ¬ RPoolFaults (Atomic.mach A) c m)
    (hs : RPoolStep (Atomic.mach A) c m B c' q) : ¬ RPoolFaults (Atomic.mach A) c' q := by
  rintro ⟨_, _, hr, fault⟩
  exact safe ⟨_, _, .step hs hr, fault⟩

/-- Every configuration reachable above has a reachable counterpart below. -/
theorem reaches (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m)
    (hr : RPoolReaches (Atomic.mach A) d n d' p) :
    ∃ c' q, RPoolReaches (Atomic.mach A) c m c' q ∧ Shift l k c' q d' p := by
  induction hr generalizing c m with
  | refl => exact ⟨_, _, .refl .., h⟩
  | step hs _ ih =>
    obtain ⟨_, _, st, rel⟩ := pool_step h (now safe) hs
    obtain ⟨_, _, run, rel'⟩ := ih rel (after safe st)
    exact ⟨_, _, .step st run, rel'⟩

private theorem exits {x : X} {V : RA.View A}
    (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m)
    (hr : RPoolExitsV (Atomic.mach A) d n B x V p) :
    ∃ U q, RPoolExitsV (Atomic.mach A) c m B x U q ∧ U ≤ V ∧ erase q = erase p := by
  induction hr generalizing c m with
  | done hd => exact ⟨_, _, .done (h.control.symm ▸ hd), h.views.main.le, same_heap h.memory⟩
  | step hs _ ih =>
    obtain ⟨_, _, st, rel⟩ := pool_step h (now safe) hs
    obtain ⟨_, _, run, hv, hm⟩ := ih rel (after safe st)
    exact ⟨_, _, .step st run, hv, hm⟩

private theorem diverges (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m)
    (hr : RPoolDiverges (Atomic.mach A) d n) : RPoolDiverges (Atomic.mach A) c m := by
  obtain ⟨D, hd, next⟩ := hr
  refine ⟨fun a s => ¬ RPoolFaults (Atomic.mach A) a s ∧ ∃ b t, Shift l k a s b t ∧ D b t,
    ⟨safe, d, n, h, hd⟩, ?_⟩
  rintro a s ⟨ok, b, t, rel, mem⟩
  rcases next b t mem with bot | ⟨B, _, _, hs, mem'⟩
  · exact .inl (rel.control.symm ▸ bot)
  · obtain ⟨_, _, st, rel'⟩ := pool_step rel (now ok) hs
    exact .inr ⟨B, _, _, st, after ok st, _, _, rel', mem'⟩

/-- Under the timestamp shift, a safe lower start can match every upper run. -/
theorem refines (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m) :
    ErasedLe d n c m := by
  refine ⟨?_, safe, fun hr => exits h safe hr, diverges h safe, ?_⟩
  · rintro ⟨_, _, hr, fault⟩
    obtain ⟨_, _, run, rel⟩ := reaches h safe hr
    exact safe ⟨_, _, run, pool_fault rel fault⟩
  · rintro ⟨_, _, hr, stuck | ⟨_, _, _, _, _, blocked⟩⟩
    · obtain ⟨_, _, run, rel⟩ := reaches h safe hr
      exact ⟨_, _, run, .inl (rel.control.symm ▸ stuck)⟩
    · exact (Atomic.not_blocked _ _ blocked).elim

/-- Inclusion for the author's fault-sensitive order on sets of erased outcomes. -/
theorem observed_le (h : ErasedLe c m d n) : Pool.OutLe (observed c m) (observed d n) := by
  unfold observed outR
  rw [ite_eq_right h.safe, ite_eq_right h.safeRight]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rintro _ ⟨_, ⟨B, x, p, hr, rfl⟩ | ⟨div, rfl⟩, rfl⟩
  · obtain ⟨_, run⟩ := hr.exitsV
    obtain ⟨_, q, hx, _, hm⟩ := h.exits run
    refine ⟨some (Res.mk B (x, q)), .inl ⟨_, _, _, hx.exits, rfl⟩, ?_⟩
    simp only [Option.map_some, Over.eraseRun_mk]
    change some (Res.mk B (x, erase q)) = some (Res.mk B (x, erase p))
    rw [hm]
  · exact ⟨none, .inr ⟨h.diverges div, rfl⟩, rfl⟩

end SSA.CASTimestampCollapse.Proofs
