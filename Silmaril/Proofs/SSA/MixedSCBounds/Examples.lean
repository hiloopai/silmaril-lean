module

public import Silmaril.SSA.MixedSCBounds.Examples.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (l : 𝔸)

/-- Generate the common memory by two successful machine actions. -/
theorem make_pair :
    (Atomic.mach 𝔸).ActStep ⟨.inr .allocAt, (.num 0, RA.View.zero)⟩ FMap.empty {l}
      (l, initialView l) (allocated l) ∧
    CASOutcomes.Step l (.num 0) (.num 1) (initialView l) (allocated l) (.inr .unit) (writer l) (updated l) ∧
    Atomic.Chain (updated l) := by
  have em : l ∉ supp (𝔸 := 𝔸) (FMap.empty : Mem 𝔸) := by rw [FMap.supp_empty]; simp
  have ea : (allocated l).val l = some ⟨first l⟩ := FMap.val_insert_self ..
  have hc : (first l).Chain := Hist.chain_one _ _ _
  refine ⟨⟨_, step_alloc .., ⟨l, 1, Nat.zero_lt_one, em, ?_, ?_, rfl⟩, ?_,
    Finset.disjoint_singleton_left.mpr em⟩, (CASOutcomes.success_iff ea hc).mpr ?_,
    (Atomic.chain_empty.insert l hc).insert l (hc.add_succ _)⟩
  · rw [Val.supp_num]; simp
  · rw [RA.View.supp_zero]; simp
  · change {l} ⊆ supp (𝔸 := 𝔸) ((l, initialView l), allocated l)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact ⟨by simp [first, Hist.firstTs_one, initialView], Hist.lastVal_one .., rfl, rfl⟩

omit [Infinite 𝔸] in
private theorem entry : (updated l).val l = some ⟨pairHistory l⟩ := FMap.val_insert_self ..

omit [Infinite 𝔸] in
private theorem now : (pairHistory l).lastVal = .num 1 :=
  Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)

omit [Infinite 𝔸] in
private theorem seen : (pairHistory l).lastTs ≤ (writer l).ts l := by
  rw [pairHistory, Hist.lastTs_add _ _ (Nat.lt_succ_self _), writer, Atomic.casVw_ts_self]
  exact le_max_right _ _

private theorem old_step : CASOutcomes.Step l (.num 1) (.num 2) (initialView l) (updated l)
    (.inl (.num 0)) (initialView l) (updated l) := by
  refine (CASOutcomes.mismatch_iff (entry l)).mpr ⟨?_, by simp, rfl, 1, initialView l, ⟨?_, .inl ?_⟩, ?_⟩
  · rw [pairHistory, Hist.firstTs_add _ _ (Nat.lt_succ_self _), first, Hist.firstTs_one,
      initialView, RA.View.set_ts_self]
  · rw [pairHistory, Hist.add_msg_ne]
    · exact Hist.one_msg_self ..
    · simp [first, Hist.lastTs_one]
  · simp [initialView]
  · exact RA.View.ext_ts (funext fun i => by simp [RA.View.sup_ts])

private theorem no_failure {B : Finset 𝔸} {v : Val 𝔸} {w : Heap 𝔸} :
    ¬ (strong 𝔸).ActStep ⟨.inr .cas, (l, .num 1, .num 2)⟩ (erase (updated l)) B (.inl v) w := by
  intro ha
  have eq := (cas_iff.mp ha).2
  simp [compareSwap, erase_val_some (entry l), now] at eq

variable (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

/-- A fault-free observer at the older view can exit returning
0 on failure. The strong pool cannot return any failure. -/
theorem strict_lower :
    ¬ RPoolFaults (pool 𝔸 F El) (testCAS l F El, Views.init (initialView l)) (updated l) ∧
    RPoolExitsV (pool 𝔸 F El) (testCAS l F El, Views.init (initialView l)) (updated l)
      ∅ (.inl (.num 0)) (initialView l) (updated l) ∧
    ∀ B v w, ¬ (sc 𝔸 F El).PoolExits (testCAS l F El) (erase (updated l)) B (.inl v) w := by
  have hs := old_step l
  refine ⟨probe_ra_safe ?_, probe_ra_exits hs, fun _ _ _ hx => no_failure l (probe_exit_step (M := sc 𝔸 F El) hx)⟩
  obtain ⟨O, he, _⟩ := hs
  exact fun hf => Option.some_ne_none O (he.symm.trans hf)

/-- At the writer's view the RA pool is fault-free and can
succeed, but never fail. SC♭ still admits the old failure. -/
theorem strict_upper :
    ¬ RPoolFaults (pool 𝔸 F El) (testCAS l F El, Views.init (writer l)) (updated l) ∧
    (∃ U n, RPoolExitsV (pool 𝔸 F El) (testCAS l F El, Views.init (writer l)) (updated l)
      ∅ (.inr .unit) U n) ∧
    (∀ B v n, ¬ RPoolExits (pool 𝔸 F El) (testCAS l F El, Views.init (writer l)) (updated l) B (.inl v) n) ∧
    (observing F El (flat 𝔸) lastHeap).PoolExits (testCAS l F El) (logs (updated l))
      ∅ (.inl (.num 0)) (logs (updated l)) := by
  have hc := (make_pair l).2.2
  have ch := hc _ _ (entry l)
  have hv := (pairHistory l).firstTs_le_lastTs.trans (seen l)
  have hs := (CASOutcomes.success_iff (w' := .num 2) (entry l) ch).mpr ⟨hv, now l, rfl, rfl⟩
  refine ⟨probe_ra_safe ?_, ⟨_, _, probe_ra_exits hs⟩, ?_,
    (mixed_projection F El).exits hc (strict_lower l F El).2.1.exits⟩
  · obtain ⟨O, he, _⟩ := hs
    exact fun hf => Option.some_ne_none O (he.symm.trans hf)
  · intro B v n hx
    obtain ⟨U, hr⟩ := hx.exitsV
    have ha := probe_ra_exit_step hr
    exact no_failure l ((cas_agrees_iff (.num 2) (entry l) ch hv).mpr
      (lastMismatch_of_seen (.num 1) (seen l)) B (.inl v) U n ha)

/-- The same view that can issue CAS has not seen the last
write for ordinary read. Neither comparison pool detects this
race fault. This is a physical pool, without an ownership premise. -/
theorem hidden_race :
    RPoolFaults (pool 𝔸 F El) (testRead l F El, Views.init (initialView l)) (updated l) ∧
    ¬ (sc 𝔸 F El).PoolFaults (testRead l F El) (erase (updated l)) ∧
    ¬ (observing F El (flat 𝔸) lastHeap).PoolFaults (testRead l F El) (logs (updated l)) := by
  refine ⟨probe_ra_faults ?_, probe_safe ?_, probe_safe ?_⟩
  · apply step_read_race (entry l)
    rw [initialView, RA.View.set_ts_self, pairHistory, Hist.lastTs_add _ _ (Nat.lt_succ_self _),
      first, Hist.lastTs_one]
    exact Nat.lt_succ_self _
  · change Std.stepD16 (𝔸 := 𝔸) .read l (erase (updated l)) ≠ none
    simp [Std.stepD16, erase_val_some (entry l)]
  · change (flat 𝔸).step ⟨.inl .read, l⟩ (logs (updated l)) ≠ none
    simp [flat, flatStep, access, logs_some (entry l)]
    exact Option.some_ne_none _

/-- The writer's current view rules out stale
mismatches on every run of this test. -/
theorem writer_matches : Matches (testCAS l F El, Views.init (writer l)) (updated l) := by
  apply probe_matches (𝔸 := 𝔸) (.inr .cas) (l, .num 1, .num 2)
  intro h he
  have eq := (entry l).symm.trans he
  cases eq
  exact lastMismatch_of_seen _ (seen l)

end Silmaril.Proofs.SSA.MixedSCBounds
