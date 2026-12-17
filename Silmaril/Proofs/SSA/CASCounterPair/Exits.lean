module

public import Silmaril.Proofs.SSA.CASCounterPair.Tails

/-! The two binders introduced before the race are kept in the
concrete exit, even though join drops the child from the roster. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {m n : Mem A} {V U : RA.View A}
    {d : ℕ} {B : Finset A} {x : Val A} {h g : Heap A}

omit [DecidableEq A] [Infinite A] in
private theorem results :
    (∃ f, Phase.race.allows f ∧ x = .num f.result) ↔ x = .num 0 ∨ x = .num 1 := by
  constructor
  · rintro ⟨_ | _, _, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.parent, True.intro, rfl⟩
    · exact ⟨.child, True.intro, rfl⟩

theorem ra_exitsN_iff :
    RPoolExitsN9BA (Atomic.mach A) d (St.init (program A), Views.init V) m B x U n ↔
      d = 6 ∧ RAOutcome m V B x U n := by
  constructor
  · intro run
    cases run with
    | done stop => exact (St.not_done_of_enabled start_enabled ⟨_, stop⟩).elim
    | step s r =>
      obtain ⟨l, t, ht, rfl, hl, rfl, rfl⟩ := (ra_alloc m V).1 s
      cases r with
      | done stop => exact (St.not_done_of_enabled (fork_enabled l) ⟨_, stop⟩).elim
      | step f tail =>
        obtain ⟨a, rfl, ha, rfl, rfl⟩ := (ra_fork l m V t ht hl).1 f
        obtain ⟨rfl, rfl, hx, post⟩ := (ra_tail l a m V t ht).1 tail
        exact ⟨rfl, results.1 hx, l, a, t, ht, by simp, hl, ha, post⟩
  · rintro ⟨rfl, hx, l, a, t, ht, rfl, hl, ha, post⟩
    have alloc := (ra_alloc m V).2 ⟨l, t, ht, rfl, hl, rfl, rfl⟩
    have spawn := (ra_fork l m V t ht hl).2 ⟨a, rfl, ha, rfl, rfl⟩
    have race := (ra_tail l a m V t ht (p := .race)).2 ⟨rfl, rfl, results.2 hx, post⟩
    simpa only [Finset.union_empty, Finset.singleton_union, Phase.remaining] using
      RPoolExitsN9BA.step alloc (.step spawn race)

theorem sc_exitsN_iff :
    (strong A).PoolExitsN d (St.init (program A)) h B x g ↔ d = 6 ∧ SCOutcome h B x g := by
  constructor
  · intro run
    cases run with
    | done stop => exact (St.not_done_of_enabled start_enabled ⟨_, stop⟩).elim
    | step s r =>
      obtain ⟨l, rfl, hl, rfl, rfl⟩ := (sc_alloc h).1 s
      cases r with
      | done stop => exact (St.not_done_of_enabled (fork_enabled l) ⟨_, stop⟩).elim
      | step f tail =>
        obtain ⟨a, rfl, ha, rfl, rfl⟩ := (sc_fork l h hl).1 f
        obtain ⟨rfl, rfl, hx, post⟩ := (sc_tail l a h).1 tail
        exact ⟨rfl, results.1 hx, l, a, by simp, hl, ha, post⟩
  · rintro ⟨rfl, hx, l, a, rfl, hl, ha, post⟩
    have alloc := (sc_alloc h).2 ⟨l, rfl, hl, rfl, rfl⟩
    have spawn := (sc_fork l h hl).2 ⟨a, rfl, ha, rfl, rfl⟩
    have race := (sc_tail l a h (p := .race)).2 ⟨rfl, rfl, results.2 hx, post⟩
    simpa only [Finset.union_empty, Finset.singleton_union, Phase.remaining] using
      Machine.PoolExitsN.step alloc (.step spawn race)

private theorem uncount {c : Pool A × Views A}
    (r : RPoolExitsN9BA (Atomic.mach A) d c m B x U n) :
    RPoolExitsV (Atomic.mach A) c m B x U n := by
  induction r with
  | done h => exact .done h
  | step s _ ih => exact .step s ih

theorem ra_exitsV_iff :
    RPoolExitsV (Atomic.mach A) (St.init (program A), Views.init V) m B x U n ↔ RAOutcome m V B x U n :=
  ⟨fun r => r.exitsN.elim fun _ k => (ra_exitsN_iff.1 k).2,
   fun post => uncount (ra_exitsN_iff.2 ⟨rfl, post⟩)⟩

theorem sc_exits_iff :
    (strong A).PoolExits (St.init (program A)) h B x g ↔ SCOutcome h B x g :=
  ⟨fun r => r.exitsN.elim fun _ k => (sc_exitsN_iff.1 k).2,
   fun post => (sc_exitsN_iff.2 ⟨rfl, post⟩).exits⟩

end SSA.CASCounterPair.Proofs
