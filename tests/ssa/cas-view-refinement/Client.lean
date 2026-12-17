module

import Silmaril.SSA.CASViewRefinement.Thms

/-! Clients of the one-way CAS rule on Neel Krishnaswami's physical RA scheduler. -/

namespace SSA.CASViewRefinement.Example

open Nom RAV

/-- No condition on earlier matching values is needed for a chain. -/
theorem on_chain {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {r : Tree (thrSig A (Atomic.asig A)).R X} {m : Mem A} {l : A}
    {w : Val A} {V : RA.View A} {h : Hist A}
    (fin : Tree.FinSupp A r) (e : m.val l = some ⟨h⟩)
    (seen : h.firstTs ≤ V.ts l) (hc : h.Chain) (ne : h.lastVal ≠ w)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    Pool.OutLe (observed (start (discard l w w r) V) m) (observed (start r V) m) :=
  (discard_refines fin e seen ((MismatchOnly.chain_iff hc _).mpr ne) safe).observed_le

/-- The input with two messages comes from a successful write. The
observer starts at the first timestamp and can still return 1. -/
theorem two_messages (l : ℕ) :
    let V := RA.View.pt l 1
    let W := RA.View.pt l 2
    let c := start (discard l (.num 0) (.num 0) (Examples.test l)) V
    let d := start (Examples.test l) V
    ∃ m n, CASOutcomes.Step l (.num 0) (.num 1) V m (.inr .unit) W n ∧
      Pool.OutLe (observed c n) (observed d n) ∧
      RPoolExitsV (Atomic.mach ℕ) c n ∅ (.inl (.num 1)) W n ∧
      ¬ Pool.OutLe (observed d n) (observed c n) := by
  let h := Hist.one 1 Nat.zero_lt_one (.num 0, RA.View.pt l 1)
  let m : Mem ℕ := FMap.single l ⟨h⟩
  let n := m.insert l ⟨CASDiscard.history l (.num 0) (.num 1)⟩
  have e : m.val l = some ⟨h⟩ := FMap.val_single_self ..
  have f : n.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩ := FMap.val_insert_self ..
  obtain ⟨ref, exit, strict⟩ := Examples.strict f
  exact ⟨m, n, CASDiscard.publish e, ref.observed_le, exit, strict⟩

/-- Even one message suffices for the raw-history separation on success. -/
theorem raw_success (l : ℕ) :
    let V := RA.View.pt l 1
    let r : Tree (thrSig ℕ (Atomic.asig ℕ)).R Unit := Tree.ret ()
    ∃ m n, CASOutcomes.Step l (.num 0) (.num 0) V m (.inr .unit) (RA.View.pt l 2) n ∧
      erase n = erase m ∧
      ¬ Pool.OutLe (outR (Atomic.mach ℕ) (start (discard l (.num 0) (.num 0) r) V) m)
        (outR (Atomic.mach ℕ) (start r V) m) := by
  let h := Hist.one 1 Nat.zero_lt_one (.num 0, RA.View.pt l 1)
  let m : Mem ℕ := FMap.single l ⟨h⟩
  have e : m.val l = some ⟨h⟩ := FMap.val_single_self ..
  have hs := CASDiscard.publish (b := .num 0) e
  exact ⟨m, _, hs, (same_value_success hs).1, success_raw () hs⟩

/-- The gapped input separates even the erased order. -/
theorem gap_reply :
    let r := discard 1 (.num 5) (.num 5) (Examples.test (0 : ℕ))
    ∃ V m, ¬ Pool.OutLe (observed (start (discard 0 (.num 0) (.num 0) r) V) m)
      (observed (start r V) m) := by
  obtain ⟨V, m, _, _, _, _, _, _, _, _, _, _, _, _, no⟩ := Examples.gap_separates
  exact ⟨V, m, no⟩

end SSA.CASViewRefinement.Example
