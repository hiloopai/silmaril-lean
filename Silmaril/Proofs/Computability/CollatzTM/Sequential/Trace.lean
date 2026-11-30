module

public import Silmaril.Computability.CollatzTM.Sequential.Defs
public import Silmaril.Computability.Collatz.Defs
import Silmaril.Proofs.Computability.CollatzTM.Sequential.Execution
import Silmaril.Computability.BusyBeaver.Beeping.Thms
import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Computability.Collatz.Thms

namespace Silmaril.Computability.CollatzTM.Sequential.Proofs

open BusyBeaver

private theorem beep_shift (c : Cfg) (t : Nat) :
    beeping.beepAtFrom c (t + 2) =
      ((machine.step c).map fun d => beeping.beepAtFrom d (t + 1)).getD false := by
  change (machine.runFrom (t + 1) c).any _ = _
  rw [machine.runFrom_succ]
  cases machine.step c <;> rfl

public theorem count_succ (c : Config State Cell) (t : Nat) :
    beepCountFrom c (t + 1) = beepCountFrom c t + (beeping.beepAtFrom c (t + 1)).toNat := by
  induction t generalizing c with
  | zero =>
    rw [beepCountFrom]
    cases h : machine.step c <;> simp [beepCountFrom, h]
  | succ t ih =>
    rw [beepCountFrom, beep_shift]
    conv => rhs; lhs; rw [beepCountFrom]
    cases machine.step c with
    | none => simp
    | some next => simp only [Option.map_some, Option.getD_some, ih, Nat.add_assoc]

private theorem count_mono (c : Cfg) : Monotone (beepCountFrom c) :=
  monotone_nat_of_le_succ (fun t => by rw [count_succ]; omega)

private def AtLeast (c : Cfg) (k : Nat) : Prop := ∃ fuel, k ≤ beepCountFrom c fuel

private theorem atLeast_after {c d : Cfg} {steps count : Nat} (h : Segment c steps count d)
    (k : Nat) : AtLeast c (count + k) ↔ AtLeast d k := by
  constructor
  · rintro ⟨fuel, hf⟩
    have hle : count + k ≤ beepCountFrom c (steps + (fuel - steps)) :=
      hf.trans (count_mono c (by omega))
    rw [count_add h.run, h.beeps] at hle
    exact ⟨fuel - steps, by omega⟩
  · rintro ⟨fuel, hf⟩
    exact ⟨steps + fuel, by rw [count_add h.run, h.beeps]; omega⟩

private theorem atLeast_ready (k n : Nat) (hn : 0 < n) (c : Cfg) (hc : Ready n c) :
    AtLeast c k ↔ ∀ j < k, ReachesOne (n + j) := by
  induction k generalizing n c with
  | zero => exact ⟨fun _ _ h => False.elim (by omega), fun _ => ⟨0, Nat.zero_le _⟩⟩
  | succ k ih =>
    by_cases h : ReachesOne n
    · obtain ⟨steps, d, hseg, hd⟩ := round_success hn hc h
      rw [show k + 1 = 1 + k by omega, atLeast_after hseg, ih (n + 1) (by omega) d hd]
      constructor
      · intro hall j hj
        cases j with
        | zero => exact h
        | succ j => simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hall j (by omega)
      · intro hall j hj
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hall (j + 1) (by omega)
    · constructor
      · rintro ⟨fuel, hf⟩
        obtain ⟨t, hle, d, hs⟩ := round_quiet_prefix hn hc h fuel
        have hnz := hf.trans (count_mono c hle)
        rw [hs.beeps] at hnz
        omega
      · intro hall
        exact False.elim (h (hall 0 (by omega)))

private theorem atLeast_iff_reaches (k : Nat) :
    (∃ fuel, k ≤ beepCount fuel) ↔ ∀ n, 0 < n → n ≤ k → ReachesOne n := by
  obtain ⟨c, hboot, hc⟩ := boot_ready
  have hb := atLeast_after hboot k
  rw [Nat.zero_add] at hb
  change AtLeast Machine.initial k ↔ _
  rw [hb, atLeast_ready k 1 (by decide) c hc]
  constructor
  · intro h n hn hle
    have he : 1 + (n - 1) = n := by omega
    exact he ▸ h (n - 1) (by omega)
  · intro h j hj
    exact h (1 + j) (by omega) (by omega)

private theorem count_const {bound : Nat} (h : ∀ t > bound, beeping.beepAt t = false)
    (t : Nat) (ht : bound ≤ t) : beepCount t = beepCount bound := by
  induction t with
  | zero =>
    have hb : bound = 0 := by omega
    rw [hb]
  | succ t ih =>
    by_cases he : t + 1 = bound
    · rw [he]
    · change beepCountFrom Machine.initial (t + 1) = beepCount bound
      rw [count_succ, show beeping.beepAtFrom Machine.initial (t + 1) = false from h _ (by omega)]
      exact ih (by omega)

private theorem exactly_iff_bounds (k : Nat) :
    EmitsExactly k ↔ AtLeast Machine.initial k ∧ ¬ AtLeast Machine.initial (k + 1) := by
  constructor
  · rintro ⟨cutoff, hc, hquiet⟩
    refine ⟨⟨cutoff, hc ▸ Nat.le_refl k⟩, ?_⟩
    rintro ⟨t, ht⟩
    have h := ht.trans (count_mono Machine.initial (Nat.le_max_left t cutoff))
    change k + 1 ≤ beepCount (max t cutoff) at h
    rw [count_const hquiet _ (Nat.le_max_right t cutoff), hc] at h
    omega
  · rintro ⟨⟨cutoff, hc⟩, hmax⟩
    have hle (t : Nat) : beepCount t ≤ k := by
      by_contra! hn
      exact hmax ⟨t, hn⟩
    refine ⟨cutoff, Nat.le_antisymm (hle cutoff) hc, ?_⟩
    intro t ht
    cases t with
    | zero => omega
    | succ t =>
      have hlow := hc.trans (count_mono Machine.initial (show cutoff ≤ t by omega))
      have hhigh := hle (t + 1)
      change beepCountFrom Machine.initial (t + 1) ≤ k at hhigh
      rw [count_succ] at hhigh
      change beeping.beepAtFrom Machine.initial (t + 1) = false
      cases h : beeping.beepAtFrom Machine.initial (t + 1) with
      | false => rfl
      | true => rw [h] at hhigh; change _ + 1 ≤ k at hhigh; omega

public theorem emits_exactly_iff_least_counterexample (k : Nat) :
    EmitsExactly k ↔ LeastCounterexample (k + 1) := by
  rw [exactly_iff_bounds]
  change ((∃ fuel, k ≤ beepCount fuel) ∧ ¬ (∃ fuel, k + 1 ≤ beepCount fuel)) ↔ _
  rw [atLeast_iff_reaches, atLeast_iff_reaches, LeastCounterexample]
  constructor
  · rintro ⟨hsmall, hmax⟩
    refine ⟨by omega, ?_, fun n hn hlt => hsmall n hn (by omega)⟩
    intro hnext
    apply hmax
    intro n hn hle
    by_cases he : n = k + 1
    · simpa only [he]
    · exact hsmall n hn (by omega)
  · rintro ⟨_, hnext, hsmall⟩
    exact ⟨fun n hn hle => hsmall n hn (by omega), fun h => hnext (h (k + 1) (by omega) (by omega))⟩

private theorem infinitely_often_iff_unbounded :
    beeping.InfinitelyOften ↔ ∀ k, AtLeast Machine.initial k := by
  constructor
  · intro h k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨fuel, hf⟩ := ih
      obtain ⟨t, ht, hb⟩ := h fuel
      cases t with
      | zero => omega
      | succ t =>
        have hlow := hf.trans (count_mono Machine.initial (show fuel ≤ t by omega))
        refine ⟨t + 1, ?_⟩
        rw [count_succ, show beeping.beepAtFrom Machine.initial (t + 1) = true from hb]
        change _ ≤ _ + 1
        omega
  · intro h
    by_contra hno
    obtain ⟨cutoff, hquiet⟩ := beeping.eventuallySilent_iff_not_infinitelyOften.mpr hno
    obtain ⟨t, ht⟩ := h (beepCount cutoff + 1)
    have hbad := ht.trans (count_mono Machine.initial (Nat.le_max_left t cutoff))
    change beepCount cutoff + 1 ≤ beepCount (max t cutoff) at hbad
    rw [count_const hquiet _ (Nat.le_max_right t cutoff)] at hbad
    omega

private theorem iterate_eq (k n : Nat) : Collatz.iterate k n = (collatzStep^[k]) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Collatz.iterate, Function.iterate_succ_apply]
    exact ih (collatzStep n)

public theorem reaches_one_iff_orbit_halts (n : Nat) : ReachesOne n ↔ Collatz.OrbitHalts n := by
  simp only [ReachesOne, Collatz.orbitHalts_iff, iterate_eq]

public theorem emits_at_least_iff (k : Nat) :
    (∃ fuel, k ≤ beepCount fuel) ↔ Collatz.EmitsAtLeast k := by
  simp only [atLeast_iff_reaches, Collatz.emitsAtLeast_iff, reaches_one_iff_orbit_halts]

public theorem infinitely_often_iff : beeping.InfinitelyOften ↔ Collatz.Conjecture := by
  rw [infinitely_often_iff_unbounded, ← Collatz.emitsInfinitely_iff]
  exact forall_congr' emits_at_least_iff

private theorem live_of_le {a b : Cfg} {fuel t p : Nat} (hs : Segment a t p b)
    (hle : fuel ≤ t) : machine.runFrom fuel a ≠ none := by
  intro h
  have he := machine.runFrom_none_of_le hle h
  rw [hs.run] at he
  contradiction

private theorem live_ready (fuel n : Nat) (hn : 0 < n) (c : Cfg) (hc : Ready n c) :
    machine.runFrom fuel c ≠ none := by
  induction fuel using Nat.strong_induction_on generalizing n c with
  | ind fuel ih =>
    by_cases h : ReachesOne n
    · obtain ⟨t, d, hs, hd⟩ := round_success hn hc h
      by_cases hle : fuel ≤ t
      · exact live_of_le hs hle
      · have hpos : 0 < t := by
          cases t with
          | zero => cases hs.beeps
          | succ t => omega
        have hr := ih (fuel - t) (by omega) (n + 1) (by omega) d hd
        rw [← show t + (fuel - t) = fuel by omega, machine.runFrom_add, hs.run]
        exact hr
    · obtain ⟨t, hle, d, hs⟩ := round_quiet_prefix hn hc h fuel
      exact live_of_le hs hle

public theorem live (fuel : Nat) : machine.runFrom fuel Machine.initial ≠ none := by
  obtain ⟨c, hs, hc⟩ := boot_ready
  by_cases hle : fuel ≤ 2
  · exact live_of_le hs hle
  · rw [← show 2 + (fuel - 2) = fuel by omega, machine.runFrom_add, hs.run]
    exact live_ready _ 1 (by decide) c hc

end Silmaril.Computability.CollatzTM.Sequential.Proofs
