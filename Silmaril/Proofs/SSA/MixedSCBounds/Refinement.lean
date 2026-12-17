module

public import Silmaril.SSA.MixedSCBounds.Refinement.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F I X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X]
  {El : I → Type} [∀ i, Nominal 𝔸 (El i)]
  {c : St 𝔸 (signature 𝔸 F El) X × Views 𝔸} {m : Mem 𝔸}

theorem matching_projection :
    Projection (X := X) (pool 𝔸 F El) (sc 𝔸 F El) erase (fun d n => Atomic.Chain n ∧ Matches d n) := by
  constructor
  intro s z B t w ⟨hc, hi⟩ hs
  refine ⟨project_step hs (supp_map_subset erase erase_smul z) ?_,
    ((mixed_projection F El).step hc hs).2, fun d n hr => hi d n (.step hs hr)⟩
  intro i k a κ b U ht ha
  cases k with
  | inl k => exact strong_project k a hc (hi s z (.refl ..) i k a κ ht) ha
  | inr g =>
    obtain ⟨hB, _, he, hp⟩ := (ghost_step El _ _ _ state_w1).mp ha
    exact (observing_step ..).mpr ⟨hB, congrArg erase he, hp⟩

/-- Any invariant giving literal projection of RA steps suffices for
equality, since nonfaulting RA already lifts every strong SC run. -/
theorem out_eq_of_projection {P : St 𝔸 (signature 𝔸 F El) X × Views 𝔸 → Mem 𝔸 → Prop}
    (up : Projection (pool 𝔸 F El) (sc 𝔸 F El) erase P) (h : P c m)
    (hn : ¬ RPoolFaults (pool 𝔸 F El) c m) :
    (outR (pool 𝔸 F El) c m).map (fun O => Option.map (over 𝔸).eraseRun '' O) =
      (sc 𝔸 F El).withSched.out (run c.1) (erase m) := by
  classical
  have he := sc_equivariant (𝔸 := 𝔸) F El
  have low := sc_below (𝔸 := 𝔸) F El
  have hs := mt (Machine.faults_run_iff he).mp (low.not_faults he hn)
  unfold outR Machine.out
  rw [RA.ifn hn, RA.ifn hs, Option.map_some]
  refine congrArg some (Set.ext fun _ => ?_)
  constructor
  · rintro ⟨_, (⟨B, x, n, hr, rfl⟩ | ⟨hd, rfl⟩), rfl⟩
    · exact .inl ⟨B, x, erase n, Machine.exits_of_poolExits (up.exits h hr), rfl⟩
    · exact .inr ⟨(Machine.diverges_run_iff he).mpr (up.diverges h hd), rfl⟩
  · rintro (⟨_, _, _, hr, rfl⟩ | ⟨hd, rfl⟩)
    · obtain ⟨_, _, _, hx, eq⟩ := Machine.poolExits_of_exits he hr
      obtain ⟨B, x, _, n, ha, eh⟩ := low.exits he hn hx
      exact ⟨_, .inl ⟨B, x, n, ha.exits, rfl⟩, congrArg some (eq.trans eh).symm⟩
    · exact ⟨none, .inr ⟨low.diverges he hn ((Machine.diverges_run_iff he).mp hd), rfl⟩, rfl⟩

variable (hn : ¬ RPoolFaults (pool 𝔸 F El) c m) (hc : Atomic.Chain m) (hi : Matches c m)
include hn hc hi

/-- Stuckness is an additional observation. Neither base machine
has a blocking action. -/
theorem deadlocks_iff : RPoolDeadlocks9BA (pool 𝔸 F El) c m ↔ (sc 𝔸 F El).PoolDeadlocks c.1 (erase m) := by
  exact ⟨matching_projection.deadlocks (pool_not_blocked F El) ⟨hc, hi⟩,
    (sc_below F El).deadlocks (sc_equivariant F El) (sc_not_blocked F El) hn⟩

/-- Equality for the source outcome functions. The projection
uses the standard nominal erasure map only, not an atomic Over. -/
theorem out_eq :
    (outR (pool 𝔸 F El) c m).map (fun O => Option.map (over 𝔸).eraseRun '' O) =
      (sc 𝔸 F El).withSched.out (run c.1) (erase m) :=
  out_eq_of_projection matching_projection ⟨hc, hi⟩ hn

end Silmaril.Proofs.SSA.MixedSCBounds
