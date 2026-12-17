module

public import Silmaril.SSA.CASCounterTermination.Defs
public import Silmaril.SSA.MixedSCBounds.Strong.Thms
public import Silmaril.SSA.MixedSCBounds.Upper.Thms

/-! Silmaril's spurious-failure comparison for Neel Krishnaswami's
two-increment client. Strong SC and SC♭ are the existing machines of
`MixedSCBounds` for `notes/concurrent/ra/cas.md` §2.1. -/

@[expose] public section
namespace SSA.CASCounterTermination

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Add the option of a read-only failure returning the current value,
even if it equals the expectation. A missing cell still faults. -/
noncomputable def weakStep : (k : Std.SEOpD16 ⊕ Atomic.Op) →
    Ref.TyDen (Std.base A) (Atomic.sig.esrc k) → Heap A →
    Option (Set (Res A (Ref.TyDen (Std.base A) (Atomic.sig.etrg k) × Heap A)))
  | .inr .cas, (l, w, u), h => (h.val l).map fun b =>
      Res.mk ∅ '' {p | p = (.inl b, h) ∨ compareSwap l w u h = some p}
  | k, a, h => strongStep k a h

/-- Strong SC with the extra failure above. There is no bound on failures. -/
noncomputable def weak (A : Type) [DecidableEq A] [Infinite A] :
    Machine A (Atomic.asig A) (Heap A) where
  step a := weakStep a.kind a.arg

end SSA.CASCounterTermination
