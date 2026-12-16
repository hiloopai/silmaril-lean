module

public import Silmaril.SSA.Refinement.LocalOutcomes.Examples.Defs
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Examples

/-! # Local action outcomes on a heap

New Silmaril examples for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/refinement.md` §4.11. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.LocalOutcomes.Examples

local notation "H" => heapMachine ℕ

/-- The whole is the heap and tokens of the environment alone. -/
theorem test_fits (a : (heapSig ℕ).Act) : FitsAt sem (test a) peer peer :=
  Proofs.test_fits a

/-- Thread zero is present and no thread is at bottom. -/
theorem test_live (a : (heapSig ℕ).Act) :
    (test a).pool.val 0 = some (call a, empty) ∧ ¬ (test a).AtBot :=
  Proofs.test_live a

/-- All read outcomes preserve the current frame. The thread can read its value
and step, even though the same action faults with the empty frame. -/
theorem read_peer (D : Finset ℕ) :
    ¬ Fault H sem (test read) peer ∧ LocalFault H sem D (test read) ∧
    (∀ B b w, (H).ActStep read peer.1 B b w → w = peer.1) ∧
    ∃ N, Step H sem (test read) peer 0 ∅ N ((test read).setThr 0 (Tree.ret (.num 0)) empty) :=
  Proofs.read_peer D

/-- The whole admits a free but no pool step preserves the frame.
The old whole-state fault test misses this non-waiting, disabled thread. -/
theorem free_peer (D : Finset ℕ) :
    ¬ Fault H sem (test free) peer ∧ LocalFault H sem D (test free) ∧
    (H).ActStep free peer.1 ∅ Tick.tick (peer.1.erase 1) ∧
    ¬ Waits H (test free) peer.1 (call free) ∧ ¬ CanStep H sem ∅ (test free) peer 0 :=
  Proofs.free_peer D

/-- Allocation really binds one name and keeps the pre-existing cell.
The name can avoid an arbitrary finite set. -/
theorem fresh_alloc (D : Finset ℕ) :
    ¬ LocalFault H sem D (test alloc) ∧
    ∃ b ∉ D, b ≠ 1 ∧ ∃ h N,
      Step H sem (test alloc) peer 0 {b} N ((test alloc).setThr 0 (Tree.ret b) (h, empty.2)) ∧
      FitsAt sem ((test alloc).setThr 0 (Tree.ret b) (h, empty.2)) peer
        (peer.1.set b (.num 0), peer.2) :=
  Proofs.fresh_alloc D

/-- A defined zero-outcome action waits without a fault or a step. -/
theorem blocked_waits (D : Finset ℕ) :
    ¬ LocalFault blocked sem D (test alloc) ∧ Waits blocked (test alloc) peer.1 (call alloc) ∧
      ¬ CanStep blocked sem ∅ (test alloc) peer 0 :=
  Proofs.blocked_waits D

/-- Both outcomes of a nondeterministic action give pool steps with their respective replies. -/
theorem both_replies (D : Finset ℕ) :
    ¬ LocalFault H sem D (test choose) ∧ ∀ b : Bool, ∃ N,
      Step H sem (test choose) peer 0 ∅ N ((test choose).setThr 0 (Tree.ret b) empty) :=
  Proofs.both_replies D

end SSA.Pool.LocalOutcomes.Examples
