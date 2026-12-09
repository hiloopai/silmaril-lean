module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase

/-! # Ranked test phases: later keys over earlier slots

`phase_iff` compares two independently given programs at different bounds,
as in `ragged_iff`. A later segment may test keys over earlier slots only,
without mentioning the latest reply, under a rank discipline `rk` shared
by both programs.
- The root segments' keys have rank at most `d`.
- A segment at depth `d' > d` has keys with `RankOK rk d'`: rank at most
  `d'`, and rank exactly `d'` or mentioning the latest reply.

The proof checks a path invariant: every pin on the reflected path has rank
at most the current depth.
- Extending the path through the common basis of two segments keeps it.
  The union basis includes tests that only one program has, and all have
  rank at most the depth.
- At a request, a next-segment key of rank `d + 1` cannot be any pin of the
  path, whichever program tested it. A key mentioning the reply cannot be a
  weakened pin. So every continuation avoids all basis pins.
- `RankOK` survives renaming and contraction (`rankOK_up`), so replay keeps
  every residual `ok`.
No replay, reflection, agreement of request heads or nonaliasing is
assumed.

`rankOK_zero`: with `rk = 0`, `RankOK rk (d + 1)` is `UsesTop`.

Not covered:
- **Adaptive tests within a segment.** Each segment is a fixed test tree,
  with keys given in advance over its entry context.
- **Unranked repeats across phases.** A later key that equals an earlier
  pin of the same rank, for instance re-testing `find(x)` after a request,
  is excluded. Normalizing such repeats by whole-program pruning through
  requests is not done here.
- The rank discipline is one sufficient condition. Avoidance of the pins on
  each reflected common-basis path is not characterized in general.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {e : Nat}
  {Δ : BoundCtx (Ty α) e} {C : Ty α}

/-- **Completeness for ranked phases, at different bounds.** -/
theorem phase_iff (hps : PureSum (α := α) (Φ := Φ) pe) (rk : Φ → Nat) (d k k' : Nat)
    (T T' : TestTree Φ Δ Δ) (F : T.LFill (phaseKit (C := C) pe rk d k))
    (F' : T'.LFill (phaseKit (C := C) pe rk d k')) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hr : ∀ q ∈ T.keys, rk q.op ≤ d) (hr' : ∀ q ∈ T'.keys, rk q.op ≤ d)
    (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) :=
  PhaseProofs.phase_iff rk hps d k k' T T' F F' hP hP' hr hr' hF hF'

/-- The rank condition survives renaming under a new binder. -/
theorem rankOK_up (rk : Φ → Nat) (d : Nat) {n m : Nat} {Γ : BoundCtx (Ty α) n}
    {Γ' : BoundCtx (Ty α) m} (X : BoundCtx.Renaming Γ Γ') (R : Ty α) (q : Query Φ (Γ.snoc R))
    (h : RankOK rk d q) : RankOK rk d (q.rename (X.up R)) :=
  PhaseProofs.rankOK_up rk d X R q h

/-- With rank zero everywhere, the condition is `UsesTop`. -/
theorem rankOK_zero (d : Nat) {n : Nat} {Δ : BoundCtx (Ty α) (n + 1)} (q : Query Φ Δ) :
    RankOK (fun _ => 0) (d + 1) q ↔ q.UsesTop :=
  PhaseProofs.rankOK_zero d q

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
