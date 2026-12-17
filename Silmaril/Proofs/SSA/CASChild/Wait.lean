module

public import Silmaril.Proofs.SSA.CASChild.Relabel

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! An arbitrary number of sibling steps can precede the next
focused step. For divergence that number need not be finite. -/

abbrev State (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] := Cfg A X × Mem A
variable {c d e : Cfg A X} {m n p : Mem A} {B C : Finset A} {z : Res A (X × Heap A)}

theorem safe_next (nf : ¬ RPoolFaults (Atomic.mach A) c m)
    (s : RPoolStep (Atomic.mach A) c m B d n) : ¬ RPoolFaults (Atomic.mach A) d n :=
  fun ⟨_, _, reach, fault⟩ => nf ⟨_, _, .step s reach, fault⟩

theorem returns_next (s : RPoolStep (Atomic.mach A) c m B d n) (h : Returns d n z) :
    Returns c m (Res.nu B z) := by
  obtain ⟨C, x, p, run, rfl⟩ := h
  exact ⟨_, _, _, .step s run, (Res.nu_mk ..).symm⟩

theorem dead_next (s : RPoolStep (Atomic.mach A) c m B d n)
    (h : RPoolDeadlocks9BA (Atomic.mach A) d n) : RPoolDeadlocks9BA (Atomic.mach A) c m :=
  let ⟨_, _, r, stuck⟩ := h
  ⟨_, _, .step s r, stuck⟩

/-- The observations after a focused step, with its private names bound. -/
structure Reply (B : Finset A) (c : Cfg A X) (m : Mem A) (d : Cfg A X) (n : Mem A) : Prop where
  returns : ∀ z, Returns c m z → Returns d n (Res.nu B z)
  div : RPoolDiverges (Atomic.mach A) c m → RPoolDiverges (Atomic.mach A) d n
  dead : RPoolDeadlocks9BA (Atomic.mach A) c m → RPoolDeadlocks9BA (Atomic.mach A) d n

theorem Reply.stutter (h : Le c m d n) (f : Disjoint B (supp (𝔸 := A) (d, n))) :
    Reply B c m d n := by
  refine ⟨fun z ret => ?_, h.diverges, h.deadlocks⟩
  have r := h.returns z ret
  rwa [Res.nu_eq_of_disjoint (f.mono_right (returns_supp r))]

theorem Reply.matchStep (s : RPoolStep (Atomic.mach A) d n B e p) (h : Le c m e p) :
    Reply B c m d n :=
  ⟨fun z r => returns_next s (h.returns z r), fun r => .of_step s (h.diverges r),
    fun r => dead_next s (h.deadlocks r)⟩

abbrev Rel (A X : Type) [DecidableEq A] [Nominal A X] := Cfg A X → Mem A → Cfg A X → Mem A → Prop

structure Wait (R : Rel A X) (F : Cfg A X → Mem A → Finset A) : Prop where
  live : ∀ {c m d n}, R c m d n → ∃ i, c.1.Enabled i
  bot : ∀ {c m d n i}, R c m d n → c.1.tree i = some ⊥ → d.1.tree i = some ⊥
  step : ∀ {c m d n B c' m'}, R c m d n → RPoolStep (Atomic.mach A) c m B c' m' →
    Disjoint B (F d n) → Reply B c' m' d n ∨ ∃ d' n', RPoolStep (Atomic.mach A) d n B d' n' ∧ R c' m' d' n'

namespace Wait

variable {R : Rel A X} {F : Cfg A X → Mem A → Finset A}

private def track (R : Rel A X) (a : State A X × State A X) (B : Finset A)
    (b : State A X × State A X) : Prop :=
  RPoolStep (Atomic.mach A) a.1.1 a.1.2 B b.1.1 b.1.2 ∧
    (R a.1.1 a.1.2 a.2.1 a.2.2 → Reply B b.1.1 b.1.2 a.2.1 a.2.2 ∨
      RPoolStep (Atomic.mach A) a.2.1 a.2.2 B b.2.1 b.2.2 ∧ R b.1.1 b.1.2 b.2.1 b.2.2)

private theorem follow (h : Wait R F) {a b : State A X × State A X} {x : X}
    (path : Machine.Chain (track R) a B b) (done : b.1.1.1.Done x) :
    let z := Res.mk B (x, erase b.1.2)
    Returns a.1.1 a.1.2 z ∧ (R a.1.1 a.1.2 a.2.1 a.2.2 → Returns a.2.1 a.2.2 z) := by
  induction path with
  | refl =>
    exact ⟨⟨_, _, _, .done done, rfl⟩, fun r => (St.not_done_of_enabled (h.live r).choose_spec ⟨x, done⟩).elim⟩
  | step s _ ih =>
    obtain ⟨ret, k⟩ := ih done
    dsimp only
    rw [← Res.nu_mk]
    refine ⟨returns_next s.1 ret, fun r => ?_⟩
    rcases s.2 r with answer | ⟨step, pair⟩
    · exact answer.returns _ ret
    · exact returns_next step (k pair)

private theorem returns (h : Wait R F) (r : R c m d n) (ret : Returns c m z) : Returns d n z := by
  obtain ⟨B, x, p, exit, rfl⟩ := ret
  obtain ⟨_, run⟩ := exit.exitsV
  obtain ⟨C, y, q, t, a, path, eq, done, obs⟩ :=
    RPoolExitsV.chain Atomic.equivariant (fun c m (a : State A X × State A X) => a.1 = (c, m))
      (fun a => F a.2.1 a.2.2) (track R) (fun c m a B c' m' e s f => by
        obtain ⟨_, d, n⟩ := a
        cases e
        by_cases pair : R c m d n
        · rcases h.step pair s f with answer | ⟨d', n', st, next⟩
          · exact ⟨((c', m'), (d, n)), ⟨s, fun _ => .inl answer⟩, rfl⟩
          · exact ⟨((c', m'), (d', n')), ⟨s, fun _ => .inr ⟨st, next⟩⟩, rfl⟩
        · exact ⟨((c', m'), (d, n)), ⟨s, fun bad => (pair bad).elim⟩, rfl⟩)
      (a := ((c, m), (d, n))) run rfl
  let f := fun p : X × RA.View A × Mem A => (p.1, erase p.2.2)
  have eqv : ∀ (π : FinPerm A) p, f (π • p) = π • f p := fun π p => Prod.ext rfl (erase_smul π p.2.2)
  have out := congrArg (Res.map f eqv) obs
  simp only [Res.map_mk, f] at out
  rw [out]
  have got := (h.follow path (show a.1.1.1.Done y from by rw [eq]; exact done)).2 r
  rwa [eq] at got

private theorem dead_of_in {k : ℕ} (h : RPoolDeadlocksIn (Atomic.mach A) k c m) :
    RPoolDeadlocks9BA (Atomic.mach A) c m := by
  induction k generalizing c m with
  | zero => exact ⟨_, _, .refl .., h⟩
  | succ k ih => obtain ⟨_, _, _, s, t⟩ := h; exact dead_next s (ih t)

private theorem deadlocks (h : Wait R F) (r : R c m d n)
    (bad : RPoolDeadlocks9BA (Atomic.mach A) c m) : RPoolDeadlocks9BA (Atomic.mach A) d n := by
  obtain ⟨k, run⟩ := bad.deadlocksIn
  clear bad
  induction k generalizing c m d n with
  | zero =>
    rcases run with ⟨_, off⟩ | ⟨_, _, _, _, _, blocked⟩
    · exact (off _ (h.live r).choose_spec).elim
    · exact (Atomic.not_blocked _ _ blocked).elim
  | succ k ih =>
    obtain ⟨_, _, _, hs, fr, tail⟩ := RPoolDeadlocksIn.avoid Atomic.equivariant run (F d n)
    rcases h.step r hs fr with answer | ⟨_, _, step, pair⟩
    · exact answer.dead (dead_of_in tail)
    · exact dead_next step (ih pair tail)

private theorem diverges (h : Wait R F) (r : R c m d n)
    (div : RPoolDiverges (Atomic.mach A) c m) : RPoolDiverges (Atomic.mach A) d n := by
  refine ⟨fun d n => RPoolDiverges (Atomic.mach A) d n ∨
    ∃ c m, R c m d n ∧ RPoolDiverges (Atomic.mach A) c m, .inr ⟨_, _, r, div⟩, ?_⟩
  rintro d n (run | ⟨c, m, pair, go⟩)
  · rcases run.step_avoid Atomic.equivariant ∅ with bot | ⟨_, _, _, step, _, tail⟩
    · exact .inl bot
    · exact .inr ⟨_, _, _, step, .inl tail⟩
  rcases go.step_avoid Atomic.equivariant (F d n) with ⟨i, bot⟩ | ⟨_, _, _, s, fr, rest⟩
  · exact .inl ⟨i, h.bot pair bot⟩
  rcases h.step pair s fr with answer | ⟨_, _, step, next⟩
  · rcases (answer.div rest).step_avoid Atomic.equivariant ∅ with bot | ⟨_, _, _, step, _, tail⟩
    · exact .inl bot
    · exact .inr ⟨_, _, _, step, .inl tail⟩
  · exact .inr ⟨_, _, _, step, .inr ⟨_, _, next, rest⟩⟩

theorem le (h : Wait R F) (r : R c m d n) : Le c m d n :=
  ⟨fun _ => h.returns r, h.diverges r, h.deadlocks r⟩

end Wait

end
end SSA.CASChild.Proofs
