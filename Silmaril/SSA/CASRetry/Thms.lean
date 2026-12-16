module

public import Silmaril.SSA.CASRetry.Defs
import Silmaril.Proofs.SSA.CASRetry

/-! Machine steps of the counter in Neel Krishnaswami's *ssa-v2*,
concurrent/ra/cas.md §7.3. A mismatch sets the expected value for
the retry. These results require no assumption about scheduling. -/

public section
namespace SSA.CASRetry

open Nom RAV CASOutcomes
variable {A : Type} {l : A} {h : Hist A}
  {a b w : Val A} {P V U : RA.View A} {t : ℕ}

/-- Even the last-message exception to readability cannot take the
retry backwards. Distinct values force a strict increase. -/
theorem later {n u : ℕ} (hm : h.msg t = some (a, P)) (ht : t ≤ n)
    (hr : h.Reads n u (b, U)) (hne : b ≠ a) : t < u :=
  Proofs.later hm ht hr hne

variable [DecidableEq A]

/-- The property holds at a fresh location when the initial message
publishes its timestamp. -/
theorem one (ht : 0 < t) (hv : t ≤ V.ts l) :
    Publishes l (Hist.one t ht (a, V)) :=
  Proofs.one ht hv

/-- The successor message of a successful CAS or exchange still
publishes its timestamp. -/
theorem append (hh : Publishes l h) :
    Publishes l (h.add (h.lastTs + 1) (Nat.succ_pos _)
      (w, Atomic.casVw l V h.last h.lastTs)) :=
  Proofs.append hh

variable [Infinite A] {m m' : Mem A}

/-- The first mismatch establishes the lower bound needed by a retry.
The incoming view can already cover this timestamp. -/
theorem acquire (e : m.val l = some ⟨h⟩) (hh : Publishes l h)
    (hs : Step l a w V m (.inl b) U m') :
    m' = m ∧ ∃ u W, h.Reads (V.ts l) u (b, W) ∧ u ≤ U.ts l :=
  Proofs.acquire e hh hs

/-- If the previous message is still present and the view covers it,
a retry expecting its value can only fail at a later message. The
resulting view covers the new timestamp, so the test can be repeated. -/
theorem retry (e : m.val l = some ⟨h⟩) (hh : Publishes l h)
    (hm : h.msg t = some (a, P)) (ht : t ≤ V.ts l)
    (hs : Step l a w V m (.inl b) U m') :
    m' = m ∧ ∃ u W, h.Reads (V.ts l) u (b, W) ∧ t < u ∧ u ≤ U.ts l :=
  Proofs.retry e hh hm ht hs

/-- After observing the last value, a retry at a view covering its
timestamp has a unique step on this chain, and the step succeeds. -/
theorem last_iff {reply : Val A ⊕ PUnit.{1}} (e : m.val l = some ⟨h⟩)
    (hc : h.Chain) (hv : h.lastTs ≤ V.ts l) :
    Step l h.lastVal w V m reply U m' ↔
      reply = .inr .unit ∧ U = Atomic.casVw l V h.last h.lastTs ∧
        m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w, U)⟩ :=
  Proofs.last_iff e hc hv

end SSA.CASRetry
