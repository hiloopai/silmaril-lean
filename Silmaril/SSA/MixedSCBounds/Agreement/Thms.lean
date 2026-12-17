module

public import Silmaril.SSA.MixedSCBounds.Agreement.Defs
public import Silmaril.SSA.MixedSCBounds.Lower.Thms
import Silmaril.Proofs.SSA.MixedSCBounds.Agreement

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 : Type}

/-- Sufficient, even if the view is ahead of the history. -/
theorem lastMismatch_of_seen {h : Hist 𝔸} {s : ℕ} (w : Val 𝔸) (hv : h.lastTs ≤ s) :
    LastMismatch h s w :=
  Proofs.SSA.MixedSCBounds.lastMismatch_of_seen w hv

variable [DecidableEq 𝔸] [Infinite 𝔸] {m n : Mem 𝔸} {l : 𝔸} {V U : RA.View 𝔸} {h : Hist 𝔸}
  {B : Finset 𝔸} {w u : Val 𝔸}

/-- Necessary as well as sufficient for a nonfaulting CAS on a
consecutive history. This compares the reply and the erased heap. -/
theorem cas_agrees_iff (u : Val 𝔸) (e : m.val l = some ⟨h⟩) (hc : h.Chain) (hv : h.firstTs ≤ V.ts l) :
    (∀ B b U n, (Atomic.mach 𝔸).ActStep ⟨.inr .cas, ((l, w, u), V)⟩ m B (b, U) n →
      (strong 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ (erase m) B b (erase n)) ↔ LastMismatch h (V.ts l) w :=
  Proofs.SSA.MixedSCBounds.cas_agrees_iff u e hc hv

/-- For projection it suffices that the history actually accessed is consecutive. -/
theorem strong_project_at (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
    {b : (Atomic.asig 𝔸).Ret k}
    (hc : ∀ l h, historyAddr k a = some l → m.val l = some ⟨h⟩ → h.Chain) (hi : CheckCAS k a V m)
    (hs : (Atomic.mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, U) n) :
    (strong 𝔸).ActStep ⟨k, a⟩ (erase m) B b (erase n) :=
  Proofs.SSA.MixedSCBounds.strong_project_at k a hc hi hs

/-- CAS mismatches are the only possible obstruction to projecting
a successful action on a chain to the strong machine. -/
theorem strong_project (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
    {b : (Atomic.asig 𝔸).Ret k} (hc : Atomic.Chain m) (hi : CheckCAS k a V m)
    (hs : (Atomic.mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, U) n) :
    (strong 𝔸).ActStep ⟨k, a⟩ (erase m) B b (erase n) :=
  Proofs.SSA.MixedSCBounds.strong_project k a hc hi hs

/-- When the view covers the last timestamp, both directions hold
on arbitrary histories, including gaps. The reply and heap are
compared, not the acquired view. -/
theorem covered_cas (e : m.val l = some ⟨h⟩) (hv : h.lastTs ≤ V.ts l)
    (w u : Val 𝔸) (B : Finset 𝔸) (b : Val 𝔸 ⊕ PUnit.{1}) (z : Heap 𝔸) :
    (strong 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ (erase m) B b z ↔
      ∃ U n, (Atomic.mach 𝔸).ActStep ⟨.inr .cas, ((l, w, u), V)⟩ m B (b, U) n ∧ erase n = z :=
  Proofs.SSA.MixedSCBounds.covered_cas e hv w u B b z

end Silmaril.SSA.MixedSCBounds
