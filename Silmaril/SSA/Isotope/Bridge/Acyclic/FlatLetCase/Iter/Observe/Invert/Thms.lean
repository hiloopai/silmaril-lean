module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Defs
public import Silmaril.Semantics.NondeterministicTrace.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert

/-! # First-request and reply-continuation inversion

For a loop that makes exactly one visible request per step (`oneStep`), in
the finite-history monad `CObs` with its Elgot iteration (the semantics of
raw runs under fully visible choice primitives, by `irun_obs`):

- `mem_iter_oneStep`: an outcome of the loop from `x` is the pending first
  request `req x` with no events, or a completed event `⟨req x, y⟩`
  followed by an outcome of the continuation `K x ⟨req x, y⟩`. The
  continuation either exits or iterates again.
- `oneStep_inversion`: if the loop has equal outcomes from `x` and `x'`,
  then `req x = req x'`. For every typed reply `y`, either both
  continuations exit with the same value, or both continue, to states `t`,
  `t'` whose loops again have equal outcomes.

Ingredients: the Elgot fixpoint law, the outcomes of `pending` (a pending
call, or one completed event per typed reply), cancellation of the leading
event in the free monoid, and the pending first request that every
iteration exhibits. That pending request separates an exit from a
continuation. No inhabitation of reply types is needed.

This is the step from equal whole-run observations to a one-step
simulation relation. Building pure state maps from that relation is
separate.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent)

variable {α Φ : Type} [HasTy Φ (Ty α)] {B S : Type} {req : S → CCall α Φ} {K : S → CEvent α Φ → B ⊕ S}

theorem mem_iter_oneStep {x : S} {c : CCall α Φ} (hc : req x = c) (r : Except (CCall α Φ) B)
    (w : FreeMonoid (CEvent α Φ)) :
    (r, w) ∈ (Silmaril.Elgot.iter (oneStep req K) x).outcomes ↔
      (r = .error c ∧ w = 1) ∨
        ∃ y v, (r, v) ∈ (Sum.elim pure (Silmaril.Elgot.iter (oneStep req K))
          (K x ⟨c.generator, c.argument, y⟩)).outcomes ∧ w = FreeMonoid.of ⟨c.generator, c.argument, y⟩ * v :=
  mem_iter_oneStep_proof hc r w

/-- **Inversion.** -/
theorem oneStep_inversion {x x' : S}
    (h : (Silmaril.Elgot.iter (oneStep req K) x).outcomes = (Silmaril.Elgot.iter (oneStep req K) x').outcomes) :
    req x = req x' ∧ ∀ y : CVal α Φ (instrTrg (τ := Ty α) (req x).generator),
      (∃ b, K x ⟨_, (req x).argument, y⟩ = .inl b ∧ K x' ⟨_, (req x).argument, y⟩ = .inl b) ∨
        ∃ t t', K x ⟨_, (req x).argument, y⟩ = .inr t ∧ K x' ⟨_, (req x).argument, y⟩ = .inr t' ∧
          (Silmaril.Elgot.iter (oneStep req K) t).outcomes = (Silmaril.Elgot.iter (oneStep req K) t').outcomes :=
  oneStep_inversion_proof h

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
