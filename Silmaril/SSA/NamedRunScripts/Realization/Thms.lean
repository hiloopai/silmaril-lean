module

public import Silmaril.SSA.NamedRunScripts.Names.Thms
import Silmaril.Proofs.SSA.NamedRunScripts.Realization

/-! When a projected word or stream admits a named environment for (T1). -/

public section

namespace SSA.NamedRunScripts

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : ℕ → E.Q}

/-- The observer can be used with any finite set of names known to the scheduler. -/
theorem named_at (h : Visible w D) (H : Finset A) : (observer w D).Named H :=
  Proofs.named_at h H

/-- Local support certificates suffice even when the sets shrink between moves. -/
theorem Exposure.visible {K : ℕ → Finset A} (h : Exposure w D K)
    (down : ∀ i, w.active (i+1) → w.active i) : Visible w D :=
  Proofs.Exposure.visible h down

/-- Literal positions realize the script with no permanent environment names. -/
theorem realizes (h : Visible w D) : Realizes w D (observer w D) (w.atPos D) :=
  Proofs.realizes h

/-- Necessity holds for arbitrary hidden state and arbitrary marks.
Only made and given names can increase support. -/
theorem Realizes.visible (r : Realizes w D E q)
    (down : ∀ i, w.active (i+1) → w.active i) : Visible w D :=
  Proofs.Realizes.visible r down

/-- Exact criterion for a finite word (including the empty word) or a stream.
The realization may have any state space with a permutation action. -/
theorem realizable_iff (down : ∀ i, w.active (i+1) → w.active i) :
    (∃ (env : Pool.Env A W F X) (_ : MulAction (FinPerm A) env.Q) (states : ℕ → env.Q),
      Realizes w D env states) ↔ Visible w D :=
  Proofs.realizable_iff down

end SSA.NamedRunScripts
