module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Replay

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

open MixedScheduler (site Both Path)
open SSA.RAModelBridge (Faults)
open SchedulerRA (agrees)
variable {c₀ : Source X} {c : Nat → Source X} {B : Nat → Finset Nat}

private noncomputable def live (root : Nat) (q : State X) : Finset Nat :=
  (q.1.1.pool.threads.image (SSA.Pool.tid root)).filter (fun t => q.2.status t = .active)

private theorem present {v w : MixedScheduler.Site X} {t : Nat}
    (h : MixedScheduler.Issue root v (.sync t .finish) w) :
    w = v ∧ t ∈ v.pool.threads.image (SSA.Pool.tid root) := by
  cases h with
  | @finish i tree ht _ =>
    exact ⟨rfl, Finset.mem_image.mpr ⟨i, SSA.St.mem_threads.mpr ⟨_, ht⟩, rfl⟩⟩

private theorem decrease {v w : State X} {i t : Nat}
    (h : (Protocol.schedule (MixedScheduler.program root)).Tr v (.effect i (.sync t .finish)) w) :
    (live root w).card < (live root v).card := by
  obtain ⟨same, here⟩ := present (MixedScheduler.effect h).1
  obtain ⟨cmd, _, _, offer⟩ := h.1
  cases cmd with
  | inl => exact offer.elim
  | inr op =>
    obtain ⟨eq, next⟩ := offer
    cases eq
    unfold Protocol.next at next
    split at next
    · contradiction
    next active =>
      have valid := not_not.mp active
      have updated := (Option.some.inj next).symm
      have ht : i ∈ live root v := Finset.mem_filter.mpr ⟨here, valid⟩
      have drop : live root w = (live root v).erase i := by
        ext u
        by_cases hit : u = i <;> simp [live, updated, same, hit]
      rw [drop]
      exact Finset.card_erase_lt_of_mem ht

private theorem progress (ctl : ControlPath root q k) (run : Linked root q k m c B) (n : Nat) :
    Both root (c n) (B n) (c (n + 1)) ∨
      (c n = c (n + 1) ∧ (live root (q (n + 1))).card < (live root (q n)).card) := by
  have h := (run n).2.2
  have step := ctl n
  cases z : k n <;> rw [z] at h step
  · exact .inl h.2
  · rename_i t a
    cases a with
    | mem => exact .inl h.2.2.1
    | sync i op =>
      cases op with
      | finish => exact .inr ⟨h.2.2, decrease step⟩
      | spawn | join | acquire | release => exact .inl h.2.1
  · exact h.elim

theorem next_step (ctl : ControlPath root q k) (run : Linked root q k m c B) (n : Nat) :
    ∃ j, n ≤ j ∧ (∀ i, n ≤ i → i ≤ j → c i = c n) ∧ Both root (c j) (B j) (c (j + 1)) := by
  generalize eq : (live root (q n)).card = bound
  induction bound using Nat.strong_induction_on generalizing n with
  | ind bound ih =>
    rcases progress ctl run n with go | ⟨same, lt⟩
    · exact ⟨n, le_rfl, fun _ h g => congrArg c (le_antisymm g h), go⟩
    · obtain ⟨j, ge, flat, go⟩ := ih _ (eq ▸ lt) (n + 1) rfl
      refine ⟨j, by omega, ?_, go⟩
      intro i hi hj
      by_cases e : i = n
      · rw [e]
      · exact (flat i (by omega) hj).trans same.symm

theorem compress (ctl : ControlPath root q k) (run : Linked root q k m c B) :
    ∃ f : Nat → Nat, f 0 = 0 ∧ StrictMono f ∧
      ∀ i, Both root (c (f i)) (B (f (i + 1) - 1)) (c (f (i + 1))) := by
  let j n := (next_step ctl run n).choose
  let f : Nat → Nat := Nat.rec 0 (fun _ n => j n + 1)
  have inc (i : Nat) : f i < f (i + 1) := Nat.lt_succ_of_le (next_step ctl run (f i)).choose_spec.1
  refine ⟨f, rfl, strictMono_nat_of_lt_succ inc, fun i => ?_⟩
  obtain ⟨ge, flat, st⟩ := (next_step ctl run (f i)).choose_spec
  rw [flat _ ge le_rfl] at st
  exact st

theorem diverges (ctl : ControlPath root q k) (run : Linked root q k m c B) :
    SSA.RAModelBridge.Diverges root (c 0) ∧
      (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run (c 0).pool) (c 0).mem.heap := by
  obtain ⟨f, hf, _, both⟩ := compress ctl run
  constructor
  · refine ⟨fun d => ∃ n, c (f n) = d, ⟨0, by rw [hf]⟩, ?_⟩
    rintro d ⟨i, rfl⟩
    exact .inr ⟨_, _, (both i).1, i + 1, rfl⟩
  · apply SSA.Machine.diverges_of_poolDiverges SSA.Std.mt_equivariant
    refine ⟨fun σ w => ∃ i, (c (f i)).pool = σ ∧ (c (f i)).mem.heap = w, ⟨0, by rw [hf], by rw [hf]⟩, ?_⟩
    rintro _ _ ⟨i, rfl, rfl⟩
    exact .inr ⟨_, _, _, (both i).2, i + 1, rfl, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
