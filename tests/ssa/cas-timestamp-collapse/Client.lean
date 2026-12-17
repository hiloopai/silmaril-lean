module

import Silmaril.SSA.CASTimestampCollapse.Thms

/-! Scheduled clients of same-value CAS on Neel Krishnaswami's physical RA machine. -/

namespace SSA.CASTimestampCollapse.Example

open Nom SepAlg RAV CASViewRefinement

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {l : A} {m n : Mem A} {V : RA.View A} {h : Hist A} {w : Val A}
  {r : Tree (thrSig A (Atomic.asig A)).R X}

/-- Initialize by any finite schedule reaching the singleton comparison point. -/
theorem after_initialization {c : Config A X}
    (reached : RPoolReaches (Atomic.mach A) c FMap.empty (start r V) m)
    (fin : Tree.FinSupp A r) (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    Pool.OutLe (observed (start (discard l w w r) V) m) (observed (start r V) m) :=
  (discard_clocked fin ((Clocked.empty _).reaches reached) e seen safe).observed_le

/-- The post can be used after *any* prefixed exit, with private names
chosen away from an arbitrary finite set. -/
theorem partial_post {P : Set (RA.View A × Mem A)} {Q : Set (X × RA.View A × Mem A)}
    {p g : Mem A} {B : Finset A} {x : X} {U : RA.View A}
    (ht : RPoolTripleV (Atomic.mach A) (St.init r) P Q) (hp : (V, p) ∈ P) (hj : Join p g m)
    (fin : Tree.FinSupp A r) (hc : Clocked (Views.init V) m)
    (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    (hx : RPoolExitsV (Atomic.mach A) (start (discard l w w r) V) m B x U n) (F : Finset A) :
    ∃ B' y W q H, Res.mk B (x, erase n) = Res.mk B' (y, H) ∧ Disjoint B' F ∧
      Join (erase q) (erase g) H ∧ V ≤ W ∧ (y, W, q) ∈ Q :=
  (discard_clocked fin hc e seen (ht V p g m hp hj).1).framed_exit ht hp hj hx F

/-- A successful write followed by a fork has a returning schedule. -/
theorem before_fork :
    ∃ l B n,
      let c := start (Examples.early l) (RA.View.pt l 1)
      let d := start (Examples.direct l) (RA.View.pt l 1)
      let m := Examples.initial l
      Pool.OutLe (observed c m) (observed d m) ∧
        RPoolExitsV (Atomic.mach ℕ) c m B () (RA.View.pt l 2) n ∧ erase n = erase m := by
  obtain ⟨l, _, _, hs, cmp, ⟨B, run⟩, _⟩ := Examples.fork_timing
  exact ⟨l, B, _, cmp.observed_le, run, (same_value_success hs).1⟩

/-- Inserting the same write beside the existing reader fails even from empty memory. -/
theorem after_fork :
    ¬ Pool.OutLe (observed (start (Examples.allocate Examples.late) RA.View.zero) FMap.empty)
      (observed (start (Examples.allocate Examples.direct) RA.View.zero) FMap.empty) :=
  Examples.interference.2.2

/-- The initialized prefix terminates safely, but the total direct program's
history-preservation post fails even as a partial triple. -/
theorem total_and_raw :
    ∃ l : ℕ,
      let V := RA.View.pt l 1
      let m := Examples.initial l
      let r : Examples.Program := Tree.ret ()
      let c := start (discard l (.num 0) (.num 0) r) V
      let Q : Set (Unit × RA.View ℕ × Mem ℕ) := {z | z.2.2 = m}
      RPoolTripleTotalV (Atomic.mach ℕ) (St.init r) {(V, m)} Q ∧
        ErasedLe c m (start r V) m ∧ ¬ RPoolDiverges (Atomic.mach ℕ) c m ∧
        ¬ RPoolDeadlocks9BA (Atomic.mach ℕ) c m ∧ ¬ RPoolTripleV (Atomic.mach ℕ) c.1 {(V, m)} Q := by
  obtain ⟨l, _, hc, hs, _⟩ := Examples.fork_timing
  obtain ⟨ht, bad⟩ := success_changes_post () hs
  have e : (Examples.initial l).val l = some ⟨Hist.one 1 Nat.zero_lt_one (.num 0, RA.View.pt l 1)⟩ :=
    wr_val_self ..
  obtain ⟨ref, div, dead⟩ := discard_total (w := .num 0) (Tree.finSupp_ret ()) hc e (by simp)
    ht rfl (join_emp _)
  exact ⟨l, ht, ref, div, dead, bad⟩

end SSA.CASTimestampCollapse.Example
