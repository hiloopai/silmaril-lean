module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Defs

/-! # Typed finite histories of raw interaction trees

`TObs t A o` reads a raw tree `t` over the free request events at a typed
result type `A`, recording what `CObs` records: a completed history ends in
the typed return, events carry the typed argument and a typed reply, in
order, and a run may stop at a pending call with its typed argument and the
history so far. Only encoded typed replies are followed; a step's event
argument must be the encoding of a typed argument.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue)
open Silmaril.Elgot.ITree (Tree)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- Raw trees of the free request interpretation over coded atoms. -/
abbrev RTree (α Φ : Type) := Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- Typed finite histories of a raw tree, as `CObs` records them. -/
inductive TObs (A : Ty α) : RTree α Φ → Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ) → Prop
  | ret {t : RTree α Φ} (v : CVal α Φ A) : t = pure (encodeValue _ A v) → TObs A t (.ok v, 1)
  | pend {t : RTree α Φ} (f : Φ) (a : CVal α Φ (instrSrc (τ := Ty α) f))
      (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) :
      t = Silmaril.Elgot.ITree.vis (Event.call f (encodeValue _ _ a)) k → TObs A t (.error ⟨f, a⟩, 1)
  | step {t : RTree α Φ} (f : Φ) (a : CVal α Φ (instrSrc (τ := Ty α) f))
      (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RTree α Φ) (y : CVal α Φ (instrTrg (τ := Ty α) f))
      {r : Except (CCall α Φ) (CVal α Φ A)} {w : FreeMonoid (CEvent α Φ)} :
      t = Silmaril.Elgot.ITree.vis (Event.call f (encodeValue _ _ a)) k →
      TObs A (k (encodeValue _ _ y)) (r, w) → TObs A t (r, FreeMonoid.of ⟨f, a, y⟩ * w)

/-- The set of typed finite histories. -/
def obs (A : Ty α) (t : RTree α Φ) : Set (Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) :=
  {o | TObs A t o}

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
