module

public import Silmaril.SSA.CASWinners.Visibility.Thms
import Silmaril.Proofs.SSA.CASWinners.Contenders

public section
namespace SSA.CASWinners

open Nom RAV CASOutcomes
variable {A : Type} {h : Hist A} {w d c : Val A} {V U P W T : RA.View A}

/-- A thread that covers the last timestamp excludes every different value. -/
theorem past_of_last {n : ℕ} (hn : h.lastTs ≤ n) : Past h h.lastVal n :=
  Proofs.past_of_last hn

variable [DecidableEq A] [Infinite A] {l : A} {m m₁ m₂ : Mem A}
  {a b : Val A ⊕ PUnit.{1}}

/-- From a singleton, the first writes and the second returns that write,
acquiring its publication. Both views need only cover initialization. The
converse constructs both steps, including their exact views and memories. -/
theorem contenders_iff {t : ℕ} {ht : 0 < t}
    (e : m.val l = some ⟨Hist.one t ht (w, P)⟩) (diff : d ≠ w) :
    (Step l w d V m a U m₁ ∧ Step l w c W m₁ b T m₂) ↔
      t ≤ V.ts l ∧ t ≤ W.ts l ∧ a = .inr .unit ∧ b = .inl d ∧
        U = Atomic.casVw l V (w, P) t ∧ T = W ⊔ U ∧
        m₁ = m.insert l ⟨(Hist.one t ht (w, P)).add (t + 1) (Nat.succ_pos _) (d, U)⟩ ∧ m₂ = m₁ :=
  Proofs.contenders_iff e diff

/-- The converse to the no-lost-update bound, local to one initialized chain.
Two writing steps are possible exactly when the first writes the expected value back
and the latest value initially matches. -/
theorem both_write_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain)
    (v : h.firstTs ≤ V.ts l) (u : h.firstTs ≤ W.ts l) :
    (∃ U m₁ T m₂, Step l w d V m (.inr .unit) U m₁ ∧
      Step l w c W m₁ (.inr .unit) T m₂) ↔ h.lastVal = w ∧ d = w :=
  Proofs.both_write_iff e hc v u

/-- Exactly one of two adjacent CAS steps must write iff the latest value
matches, the first update changes it, and at least one of the two incoming
views excludes old mismatches. For either order both updates must change it. -/
theorem exactly_one_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain)
    (v : h.firstTs ≤ V.ts l) (u : h.firstTs ≤ W.ts l) :
    (∀ a U m₁ b T m₂, Step l w d V m a U m₁ → Step l w c W m₁ b T m₂ →
      (a = .inr .unit ↔ b ≠ .inr .unit)) ↔
      h.lastVal = w ∧ d ≠ w ∧ (Past h w (V.ts l) ∨ Past h w (W.ts l)) :=
  Proofs.exactly_one_iff e hc v u

end SSA.CASWinners
