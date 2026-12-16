module

public import Silmaril.SSA.CASOutcomes.Defs
import Silmaril.Proofs.SSA.CASOutcomes

/-! Silmaril results on Neel Krishnaswami's *ssa-v2* (§§1.3 and 5.4
of concurrent/ra/cas.md). The statements concern individual machine steps. -/

public section
namespace SSA.CASOutcomes

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {w w' b : Val A}
  {V U : RA.View A} {m m' : Mem A} {h : Hist A}

/-- Mismatch is possible at *any* readable message of a different value.
No chain assumption is needed. The view acquires the message's publication. -/
theorem mismatch_iff (e : m.val l = some ⟨h⟩) :
    Step l w w' V m (.inl b) U m' ↔
      h.firstTs ≤ V.ts l ∧ b ≠ w ∧ m' = m ∧
        ∃ t P, h.Reads (V.ts l) t (b, P) ∧ U = V ⊔ P :=
  Proofs.mismatch_iff e

/-- On a consecutive history, successful CAS is possible exactly at
the last value, provided the caller has seen the first timestamp. -/
theorem success_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain) :
    Step l w w' V m (.inr .unit) U m' ↔
      h.firstTs ≤ V.ts l ∧ h.lastVal = w ∧ U = Atomic.casVw l V h.last h.lastTs ∧
        m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w', U)⟩ :=
  Proofs.success_iff e hc

/-- Two updates by a writer, then a choice for an observer still at the
original timestamp. It can either acquire the first update on mismatch,
strictly raising its view, or read the second and succeed. -/
theorem stale_or_success (e : m.val l = some ⟨h⟩) (hc : h.Chain)
    (hv : V.ts l = h.lastTs) (hd : b ≠ w) :
    ∃ V₁ m₁ V₂ m₂ U V₃ m₃,
      Step l h.lastVal b V m (.inr .unit) V₁ m₁ ∧
      Step l b w V₁ m₁ (.inr .unit) V₂ m₂ ∧
      Step l w w' V m₂ (.inl b) U m₂ ∧ V.ts l < U.ts l ∧
      Step l w w' V m₂ (.inr .unit) V₃ m₃ :=
  Proofs.stale_or_success e hc hv hd

end SSA.CASOutcomes
