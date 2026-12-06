module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Defs

/-! # The canonical paired machine of the observation order

A fully visible deterministic request machine, observed from a state, is an
interaction tree: it returns, requests, or diverges. Its weak observations
(`RawChoice.obs`) are its finite typed histories. Over a fully visible
signature they range over every reply at every request.

**A typed label-lowering simulation** (`TypedLowerSim le A S`). A relation
on such trees. Related trees satisfy:
- if the left one returns a typed value of `A`, the right one returns the
  same value;
- if the left one requests `f` at a typed operand, the right one requests a
  label `g` with `le f g` at the **same** operand. Their successors at every
  typed reply of `f` are again related.

The operand and the replies are compared as untyped encoded values, so no
type casts appear in the definition. Related labels have equal types
(`LabelSig`), and the proofs carry the casts.

Its canonical instance is the relation `ObsLe le (obs A ·) (obs A ·)`
itself: the paired machine whose states are observation-ordered pairs and
whose steps pair the two requests.

**Reachability.** `Reach t u`: `u` is reached from `t` by following
requests with typed replies. `PReach le (t, t') (u, u')`: the paired
machine reaches `(u, u')`. At each step the two sides request related labels
at the same operand and take the same reply.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Elgot.ITree (Tree vis)
open Silmaril.Isotope.Semantics (encodeValue)

variable {α F : Type} [HasTy F (Ty α)]

/-- **A typed label-lowering simulation.** -/
def TypedLowerSim (le : F → F → Bool) (A : Ty α) (S : RTree α F → RTree α F → Prop) : Prop :=
  (∀ t t' (v : CVal α F A), S t t' →
    t = (pure (encodeValue _ A v) : Tree (Event F (RAtom α F)) _) → t' = pure (encodeValue _ A v)) ∧
  (∀ t t' (f : F) (a : CVal α F (instrSrc (τ := Ty α) f)) (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
    S t t' → t = vis (Event.call f (encodeValue _ _ a)) k →
    ∃ (g : F) (k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      le f g = true ∧ t' = vis (Event.call g (encodeValue _ _ a)) k' ∧
      ∀ y : CVal α F (instrTrg (τ := Ty α) f), S (k (encodeValue _ _ y)) (k' (encodeValue _ _ y)))

/-- **Reachable states** of a machine: follow requests with typed replies. -/
inductive Reach : RTree α F → RTree α F → Prop
  | refl (t : RTree α F) : Reach t t
  | step {t u : RTree α F} (f : F) (a : CVal α F (instrSrc (τ := Ty α) f))
      (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F) (y : CVal α F (instrTrg (τ := Ty α) f)) :
      t = vis (Event.call f (encodeValue _ _ a)) k → Reach (k (encodeValue _ _ y)) u → Reach t u

/-- **Reachable states of the paired machine**: the two sides request related
labels at the same operand and take the same typed reply. -/
inductive PReach (le : F → F → Bool) : RTree α F × RTree α F → RTree α F × RTree α F → Prop
  | refl (p : RTree α F × RTree α F) : PReach le p p
  | step {t t' : RTree α F} {q : RTree α F × RTree α F} (f g : F) (a : CVal α F (instrSrc (τ := Ty α) f))
      (k k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F) (y : CVal α F (instrTrg (τ := Ty α) f)) :
      le f g = true → t = vis (Event.call f (encodeValue _ _ a)) k → t' = vis (Event.call g (encodeValue _ _ a)) k' →
      PReach le (k (encodeValue _ _ y), k' (encodeValue _ _ y)) q → PReach le (t, t') q

end Silmaril.Isotope.Bridge.NamedFlat
