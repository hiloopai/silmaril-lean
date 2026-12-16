module

public import Silmaril.SSA.LocalDivergence.Relay.Painted.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.MovePaint

/-!
# Environment moves with a replaced credential

In Neel Krishnaswami's pool calculus, it suffices that the environment hold
no share of the private lock before or after a move. In particular, creating
a lock there would put its whole cell in the environment's resulting part.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Pool

variable {X : Type} {σ τ σ' : Config X} {y : ℤ} {c : Credit} {g g' : PartR}

/-- Replay the exact label and environment parts, preserving the target's thread pool. -/
theorem Painted.move {m : MvLbl ℤ World Formula X} (hp : Painted y c σ τ)
    (hg : g.2.2.1.val y = none) (hg' : g'.2.2.1.val y = none) (hm : Move sem σ g m σ' g')
    (ht : τ.toTbl.Good sem) (hf : Fits sem σ' g') :
    ∃ τ', Move sem τ g m τ' g' ∧ Painted y c σ' τ' ∧ τ'.pool = τ.pool ∧ Fits sem τ' g' :=
  Proofs.MovePaint.move hp hg hg' hm ht hf

/-- Replay an environment transition with the same states and known names. -/
theorem Painted.emove {Q : Type} {part : Q → PartR}
    {mv : Q → Finset ℤ → Finset ℤ → MvLbl ℤ World Formula X → Q → Prop}
    {D D' : Finset ℤ} {q q' : Q} (hp : Painted y c σ τ)
    (hg : (part q).2.2.1.val y = none) (hg' : (part q').2.2.1.val y = none)
    (hm : EMove sem part mv (D, σ, q) (D', σ', q')) (ht : τ.toTbl.Good sem) :
    ∃ τ', EMove sem part mv (D, τ, q) (D', τ', q') ∧ Painted y c σ' τ' ∧ τ'.pool = τ.pool :=
  Proofs.MovePaint.emove hp hg hg' hm ht

end SSA.LocalDivergence.Relay
