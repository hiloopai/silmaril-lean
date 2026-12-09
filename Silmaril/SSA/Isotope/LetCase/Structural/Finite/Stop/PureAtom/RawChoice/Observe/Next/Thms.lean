module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next

/-! # First-exchange and next-pending inversion of typed histories

For a raw tree that starts with the request `f a` (`vis (call f ⌜a⌝) k`):
- `obs_vis_pending_iff`: its only pending history with no completed events is
  the pending call `⟨f, a⟩`;
- `obs_vis_next_iff`: a history whose first completed event is `⟨f, a, y⟩`
  is exactly that event prefixed to a history of the continuation at the
  encoded reply `k ⌜y⟩`. The first event cancels in the free monoid, and the
  reply is recovered from the event;
- `obs_vis_next_pending_iff`: if `k ⌜y⟩` starts with the request `g b`, the
  pending histories after the single event `⟨f, a, y⟩` are exactly the
  pending call `⟨g, b⟩`;
- `obs_ne_of_next_pending`: two such trees with the same first request but
  different next requests after the same typed reply have different typed
  weak observations.

This is the two-exchange separation used to reject a pair of runs that agree
on their first request and disagree on the second.
- `obs_ne_of_first`: trees whose first requests differ have different typed
  weak observations;
- `obs_ne_of_next_ret`: two such trees that return different typed values
  after the same typed reply have different typed weak observations;
- `obs_vis_cancel`: equal observations of two trees with the same first
  request stay equal after every typed reply, so a separation at a later
  exchange lifts through a common prefix.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue)
open Silmaril.Elgot.ITree (Tree vis)

variable {α Φ : Type} [HasTy Φ (Ty α)]

theorem obs_vis_pending_iff {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (c : CCall α Φ) :
    ((.error c, 1) : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) ∈
        obs A (vis (Event.call f (encodeValue _ _ a)) k) ↔ c = ⟨f, a⟩ :=
  obs_vis_pending_iff_proof a k c

theorem obs_vis_next_iff {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (r : Except (CCall α Φ) (CVal α Φ A)) (w : FreeMonoid (CEvent α Φ)) :
    (r, FreeMonoid.of ⟨f, a, y⟩ * w) ∈ obs A (vis (Event.call f (encodeValue _ _ a)) k) ↔
      (r, w) ∈ obs A (k (encodeValue _ _ y)) :=
  obs_vis_next_iff_proof a k y r w

theorem obs_vis_next_pending_iff {A : Ty α} {f g : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (b : CVal α Φ (instrSrc (τ := Ty α) g)) (k₂ : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (hk : k (encodeValue _ _ y) = vis (Event.call g (encodeValue _ _ b)) k₂) (c : CCall α Φ) :
    ((.error c, FreeMonoid.of ⟨f, a, y⟩) : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) ∈
        obs A (vis (Event.call f (encodeValue _ _ a)) k) ↔ c = ⟨g, b⟩ :=
  obs_vis_next_pending_iff_proof a k y b k₂ hk c

/-- **Two-exchange separation.** -/
theorem obs_ne_of_next_pending {A : Ty α} {f g g' : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k k' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (b : CVal α Φ (instrSrc (τ := Ty α) g)) (b' : CVal α Φ (instrSrc (τ := Ty α) g'))
    (k₂ k₂' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (hk : k (encodeValue _ _ y) = vis (Event.call g (encodeValue _ _ b)) k₂)
    (hk' : k' (encodeValue _ _ y) = vis (Event.call g' (encodeValue _ _ b')) k₂')
    (hne : (⟨g, b⟩ : CCall α Φ) ≠ ⟨g', b'⟩) :
    obs A (vis (Event.call f (encodeValue _ _ a)) k) ≠ obs A (vis (Event.call f (encodeValue _ _ a)) k') :=
  obs_ne_of_next_pending_proof a k k' y b b' k₂ k₂' hk hk' hne

/-- **First-exchange cancellation.** Two trees with the same first request
and equal typed weak observations have equal observations after every typed
reply. Separations at a later exchange therefore lift through a common
prefix. -/
theorem obs_vis_cancel {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k k' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (h : obs A (vis (Event.call f (encodeValue _ _ a)) k) = obs A (vis (Event.call f (encodeValue _ _ a)) k')) :
    obs A (k (encodeValue _ _ y)) = obs A (k' (encodeValue _ _ y)) :=
  Set.ext fun ⟨r, w⟩ => (obs_vis_next_iff a k y r w).symm.trans (h ▸ obs_vis_next_iff a k' y r w)

/-- **Separation by the returned value.** Two trees with the same first
request that, after the same typed reply, return different typed values have
different typed weak observations. -/
theorem obs_ne_of_next_ret {A : Ty α} {f : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (k k' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
    (v v' : CVal α Φ A) (hk : k (encodeValue _ _ y) = pure (encodeValue _ A v))
    (hk' : k' (encodeValue _ _ y) = pure (encodeValue _ A v')) (hne : v ≠ v') :
    obs A (vis (Event.call f (encodeValue _ _ a)) k) ≠ obs A (vis (Event.call f (encodeValue _ _ a)) k') :=
  obs_ne_of_next_ret_proof a k k' y v v' hk hk' hne

/-- **Separation by the first request.** Two trees whose first requests
differ have different typed weak observations. -/
theorem obs_ne_of_first {A : Ty α} {f g : Φ} (a : CVal α Φ (instrSrc (τ := Ty α) f))
    (b : CVal α Φ (instrSrc (τ := Ty α) g)) (k k' : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ)
    (hne : (⟨f, a⟩ : CCall α Φ) ≠ ⟨g, b⟩) :
    obs A (vis (Event.call f (encodeValue _ _ a)) k) ≠ obs A (vis (Event.call g (encodeValue _ _ b)) k') :=
  fun h => hne (by rw [← obs_vis_pending_iff b k', ← h]; exact (obs_vis_pending_iff a k _).mpr rfl)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
