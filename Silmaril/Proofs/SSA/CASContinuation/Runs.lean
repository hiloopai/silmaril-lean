module

public import Silmaril.Proofs.SSA.CASContinuation.Pool

/-! Alpha-conversion at each fresh step, including on infinite paths.
There is no global reservation of the discarded names. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {c d : Cfg A X} {m n : Mem A} {G B : Finset A} {x : X}

abbrev State (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] := Cfg A X × Mem A

@[expose] def Step (a : State A X) (B : Finset A) (b : State A X) : Prop :=
  RPoolStep (machine A) a.1 a.2 B b.1 b.2

theorem chain_exits {a b : State A X} (s : Machine.Chain Step a B b) (done : b.1.1.Done x) :
    RPoolExitsV (machine A) a.1 a.2 B x (b.1.2.view Thr.main) b.2 := by
  induction s with
  | refl => exact .done done
  | step hs _ ih => exact .step hs (ih done)

theorem project {B' : Finset A} {y : X} {U V : RA.View A}
    (h : Res.mk B (x, U, m) = Res.mk B' (y, V, n)) :
    Res.mk B (x, erase m) = Res.mk B' (y, erase n) := by
  let f := fun p : X × RA.View A × Mem A => (p.1, erase p.2.2)
  have eqv : ∀ (π : FinPerm A) p, f (π • p) = π • f p :=
    fun π p => Prod.ext rfl (erase_smul π p.2.2)
  simpa only [Res.map_mk] using congrArg (Res.map f eqv) h

private theorem Link.returns (h : Link G c m d n) {z : Res A (X × Heap A)}
    (ret : Returns c m z) : Returns d n z := by
  obtain ⟨B, x, m', exit, rfl⟩ := ret
  obtain ⟨V, run⟩ := exit.exitsV
  obtain ⟨C, y, p, c', a, s, link, done, eq⟩ :=
    RPoolExitsV.chain Atomic.machW_equivariant
      (fun c m (a : State A X) => Link G c m a.1 a.2)
      (fun a => G ∪ supp a.2 ∪ supp a.1.2) Step
      (fun _ _ _ _ _ _ l step fr => by
        obtain ⟨d', n', hs, pair⟩ := l.step step fr
        exact ⟨(d', n'), hs, pair⟩) (a := (d, n)) run h
  refine ⟨C, y, a.2, (chain_exits s (link.1 ▸ done)).exits, ?_⟩
  rw [← link.2.2.erased]
  exact (project eq).symm

private theorem Link.faults (h : Link G c m d n)
    (f : RPoolFaults (machine A) c m) : RPoolFaults (machine A) d n := by
  obtain ⟨k, run⟩ := f.faultsIn
  clear f
  induction k generalizing c m d n with
  | zero => exact ⟨_, _, .refl .., h.fault run⟩
  | succ k ih =>
    obtain ⟨_, _, _, hs, fr, tail⟩ :=
      RPoolFaultsIn.avoid Atomic.machW_equivariant run (G ∪ supp n ∪ supp d.2)
    obtain ⟨_, _, s, link⟩ := h.step hs fr
    obtain ⟨_, _, reach, fault⟩ := ih link tail
    exact ⟨_, _, .step s reach, fault⟩

private theorem Link.deadlocks (h : Link G c m d n)
    (f : RPoolDeadlocks9BA (machine A) c m) : RPoolDeadlocks9BA (machine A) d n := by
  obtain ⟨k, run⟩ := f.deadlocksIn
  clear f
  induction k generalizing c m d n with
  | zero => exact ⟨_, _, .refl .., h.stuck run⟩
  | succ k ih =>
    obtain ⟨_, _, _, hs, fr, tail⟩ :=
      RPoolDeadlocksIn.avoid Atomic.machW_equivariant run (G ∪ supp n ∪ supp d.2)
    obtain ⟨_, _, s, link⟩ := h.step hs fr
    obtain ⟨_, _, reach, stuck⟩ := ih link tail
    exact ⟨_, _, .step s reach, stuck⟩

private theorem Link.diverges (h : Link G c m d n)
    (f : RPoolDiverges (machine A) c m) : RPoolDiverges (machine A) d n := by
  refine ⟨fun d n => ∃ c m, Link G c m d n ∧ RPoolDiverges (machine A) c m,
    ⟨c, m, h, f⟩, ?_⟩
  rintro d n ⟨c, m, link, run⟩
  rcases RPoolDiverges.step_avoid Atomic.machW_equivariant run (G ∪ supp n ∪ supp d.2) with
    bot | ⟨B, c', m', hs, fr, tail⟩
  · exact .inl (link.1 ▸ bot)
  · obtain ⟨_, _, s, pair⟩ := link.step hs fr
    exact .inr ⟨B, _, _, s, c', m', pair, tail⟩

theorem same (h : Link G c m d n) : Same c m d n :=
  ⟨fun _ => ⟨h.returns, h.symm.returns⟩, ⟨h.faults, h.symm.faults⟩,
    ⟨h.diverges, h.symm.diverges⟩, ⟨h.deadlocks, h.symm.deadlocks⟩⟩

private theorem observed_safe (h : ¬ RPoolFaults (machine A) c m) :
    observed c m = some {o | (∃ z, Returns c m z ∧ o = some z) ∨
      (RPoolDiverges (machine A) c m ∧ o = none)} := by
  rw [observed, outR, ite_eq_right h, Option.map_some]
  apply congrArg some
  ext o
  constructor
  · rintro ⟨_, (⟨B, x, n, run, rfl⟩ | ⟨div, rfl⟩), rfl⟩
    · exact .inl ⟨_, ⟨B, x, n, run, rfl⟩, by rw [Option.map_some, Over.eraseRun_mk]; rfl⟩
    · exact .inr ⟨div, rfl⟩
  · rintro (⟨_, ⟨B, x, n, run, rfl⟩, rfl⟩ | ⟨div, rfl⟩)
    · exact ⟨_, .inl ⟨B, x, n, run, rfl⟩, by rw [Option.map_some, Over.eraseRun_mk]; rfl⟩
    · exact ⟨none, .inr ⟨div, rfl⟩, rfl⟩

theorem observed_eq (h : Same c m d n) : observed c m = observed d n := by
  by_cases f : RPoolFaults (machine A) c m
  · simp only [observed, outR, ite_eq_left f, ite_eq_left (h.faults.mp f), Option.map_none]
  · rw [observed_safe f, observed_safe (fun g => f (h.faults.mpr g))]
    simp only [h.returns, h.diverges]

theorem reset {Y : Type} [Nominal A Y] {out : Val A → Y} {y : Y} {V U : RA.View A}
    (hs : HasSupp (CASWinners.Flip.program out))
    (run : RPoolExitsV (Atomic.mach A) (St.init (CASWinners.Flip.program out), Views.init V) m B y U n)
    (τ : CASChoice.Pool A X) : Same (τ, Views.init U) n (τ, Views.init V) m := by
  obtain ⟨rfl, fm, _, _, l, hl, t, _, rfl⟩ := CASWinners.Flip.clean hs run
  refine same (G := B) ⟨rfl, ViewsEq.init ?_, MemEq.same fun a ha => ?_⟩
  · exact fun x hx => RA.View.set_ts_ne V t (fun eq => hx (eq ▸ hl))
  · exact FMap.val_eq_none fun hit => Finset.disjoint_left.mp fm ha (FMap.dom_subset_supp _ hit)

theorem after_cas {V U : RA.View A} {b : Bit}
    (run : RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n)
    (σ : CASChoice.Pool A X) : Same (σ, Views.init U) n (σ, Views.init V) m :=
  reset (CASWinners.Flip.supported fun π w => ((tested A).equiv none π w).symm)
    (cas_run.mp run) σ

end SSA.CASContinuation.Proofs
