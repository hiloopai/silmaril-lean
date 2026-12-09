module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe

/-! # Typed finite histories of raw interaction trees

Exact equality with `CObs` outcomes, including pending calls:
- `obs_pure_iff`: a return of an encoded typed value has the single completed
  history with that value and no events.
- `obs_vis_iff`: a call step has the pending history of that call, or a typed
  reply prefixed, in order, to a history of the continuation.
- `obs_request_bind`, `obs_request`: a request bound to a continuation has
  the histories of `pending f a >>= g` when each reply's continuation has
  those of `g`.
- `obs_prim_effectful_bind`, `obs_prim_pure_bind`: the same for the raw
  choice primitive against `(choiceModel pe ch).eval f a >>= g`: these are
  the `op` steps of a whole-run comparison.

Not here: the whole-run comparison by induction on LetCase derivations.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue)
open Silmaril.Elgot.ITree (Tree vis)

variable {α Φ : Type} [HasTy Φ (Ty α)]

theorem obs_pure_iff {A : Ty α} (v : CVal α Φ A) (o : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) :
    TObs A (pure (encodeValue _ A v) : Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))) o ↔
      o = (.ok v, 1) :=
  RawChoice.obs_pure_iff_proof v o

theorem obs_vis_iff {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (o : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) :
    TObs A (vis (Event.call f (encodeValue _ _ a)) k) o ↔
      o = (.error ⟨f, a⟩, 1) ∨
        ∃ (y : CVal α Φ (instrTrg (τ := Ty α) f)) (r : Except (CCall α Φ) (CVal α Φ A))
          (w : FreeMonoid (CEvent α Φ)), TObs A (k (encodeValue _ _ y)) (r, w) ∧
          o = (r, FreeMonoid.of ⟨f, a, y⟩ * w) :=
  RawChoice.obs_vis_iff_proof a k o

theorem obs_request_bind {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (g : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ (CVal α Φ A))
    (hk : ∀ y, obs A (k (encodeValue _ _ y)) = (g y).outcomes) :
    obs A (vis (Event.call f (encodeValue _ _ a)) k) = (pending f a >>= g).outcomes :=
  RawChoice.obs_request_bind_proof a k g hk

theorem obs_request {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f)) :
    obs (instrTrg (τ := Ty α) f) (vis (Event.call f (encodeValue _ _ a)) pure) = (pending f a).outcomes :=
  RawChoice.obs_request_proof a

variable {ε : Type} [HasEff Φ ε] {pe : ε} {ch : Choice α Φ} {f : Φ}

theorem obs_prim_effectful_bind {A : Ty α} (hf : ¬ IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))
    (g : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ (CVal α Φ A))
    (hk : ∀ y, obs A (k (encodeValue _ _ y)) = (g y).outcomes) :
    obs A ((choicePrimitive pe ch f (encodeValue _ _ a) >>= k :
      Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))) =
        ((choiceModel pe ch).eval f a >>= g).outcomes :=
  RawChoice.obs_prim_effectful_bind_proof hf a k g hk

theorem obs_prim_pure_bind {A : Ty α} (htot : ChoiceTotal pe ch) (hf : IsPure pe f)
    (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))
    (g : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ (CVal α Φ A))
    (hk : ∀ y, obs A (k (encodeValue _ _ y)) = (g y).outcomes) :
    obs A ((choicePrimitive pe ch f (encodeValue _ _ a) >>= k :
      Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))) =
        ((choiceModel pe ch).eval f a >>= g).outcomes :=
  RawChoice.obs_prim_pure_bind_proof htot hf a k g hk

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
