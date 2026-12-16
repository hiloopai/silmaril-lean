module

public import Silmaril.SSA.CASDiscard.Defs
import Silmaril.Proofs.SSA.CASDiscard

/-! The failure of discard for same-value compare-and-swap in
Neel Krishnaswami's *ssa-v2*, concurrent/ra/cas.md §§5.4 and 8.1. -/

public section
namespace SSA.CASDiscard

open Nom RAV CASOutcomes
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {a b w v x : Val A}
  {V U : RA.View A} {m m' : Mem A} {h : Hist A} {reply : Val A ⊕ PUnit.{1}}

/-- The empty-binder interface covers every CAS step of the machine. -/
theorem binder_empty {B : Finset A}
    (hs : (Atomic.mach A).ActStep ⟨.inr .cas, ((l, w, v), V)⟩ m B (reply, U) m') :
    B = ∅ ∧ Step l w v V m reply U m' :=
  Proofs.binder_empty hs

/-- Local currency suffices to make a mismatch return the latest value
without changing even the view. No consecutiveness premise is needed. -/
theorem current_iff (e : m.val l = some ⟨h⟩)
    (ht : h.lastTs ≤ V.ts l) (hv : h.lastVw ≤ V) :
    Step l w v V m (.inl x) U m' ↔
      h.lastVal ≠ w ∧ x = h.lastVal ∧ U = V ∧ m' = m :=
  Proofs.current_iff e ht hv

/-- The history in the counterexample is reachable by a single successful write. -/
theorem publish (e : m.val l = some ⟨Hist.one 1 Nat.zero_lt_one (a, RA.View.pt l 1)⟩) :
    Step l a b (RA.View.pt l 1) m (.inr .unit) (RA.View.pt l 2)
      (m.insert l ⟨history l a b⟩) :=
  Proofs.publish e

/-- With two different values, trying to write the old one back has
exactly one outcome. It returns the new value and acquires time 2. -/
theorem prefix_iff (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) :
    Step l a a (RA.View.pt l 1) m reply U m' ↔
      reply = .inl b ∧ U = RA.View.pt l 2 ∧ m' = m :=
  Proofs.prefix_iff e hab

/-- Discard fails at the level of replies alone. The old value can be
observed directly. No two-step execution with the same-value prefix
can return it, regardless of the final view or memory. -/
theorem separates (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) (haw : a ≠ w) :
    Step l w v (RA.View.pt l 1) m (.inl a) (RA.View.pt l 1) m ∧
    ¬ ∃ r U m₁ U' m₂,
      Step l a a (RA.View.pt l 1) m r U m₁ ∧ Step l w v U m₁ (.inl a) U' m₂ :=
  Proofs.separates e hab haw

/-- The prefixed program can still finish on mismatch at the newer
value. The direct program can also return that value. -/
theorem shared_reply (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) (hbw : b ≠ w) :
    Step l w v (RA.View.pt l 1) m (.inl b) (RA.View.pt l 2) m ∧
    Step l a a (RA.View.pt l 1) m (.inl b) (RA.View.pt l 2) m ∧
    Step l w v (RA.View.pt l 2) m (.inl b) (RA.View.pt l 2) m :=
  Proofs.shared_reply e hab hbw

/-- The programs differ on a returning observation in the machine's
name quotient. Neither the prefix's reply nor the final view is exposed. -/
theorem exits_differ (e : m.val l = some ⟨history l a b⟩) (hab : a ≠ b) (haw : a ≠ w) :
    (Atomic.mach A).ExitsTo (direct l w v (RA.View.pt l 1)) m (Res.mk ∅ (.inl a, m)) ∧
    ¬ (Atomic.mach A).ExitsTo (prefixed l a w v (RA.View.pt l 1)) m (Res.mk ∅ (.inl a, m)) :=
  Proofs.exits_differ e hab haw

end SSA.CASDiscard
