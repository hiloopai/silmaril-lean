module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Defs

/-! # Reachable agreement of request spines

`Spine.Agree sp sp'` relates two spines that issue the same requests until
one of two things happens:
- both end;
- they reach a shared request whose reply type has no value in the
  separating model. After that request nothing is observable, so the two
  suffixes may differ arbitrarily.

An empty reply is not a missing request. The shared request itself is still
issued and logged; only its continuation is dead.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- Equal requests up to the end or up to the first shared request with an
uninhabited reply. -/
inductive Spine.Agree : {n : Nat} → {Δ : BoundCtx (Ty α) n} → Spine Φ Δ → Spine Φ Δ → Prop where
  | done {n : Nat} {Δ : BoundCtx (Ty α) n} : Spine.Agree (Spine.done (Φ := Φ) (Δ := Δ)) .done
  | dead {n : Nat} {Δ : BoundCtx (Ty α) n} {g : Φ} {a : Symbol Δ (instrSrc (τ := Ty α) g)}
      {rest rest' : Spine Φ (Δ.snoc (instrTrg (τ := Ty α) g))}
      (empty : IsEmpty (CVal α Φ (instrTrg (τ := Ty α) g))) :
      Spine.Agree (.step g a rest) (.step g a rest')
  | step {n : Nat} {Δ : BoundCtx (Ty α) n} {g : Φ} {a : Symbol Δ (instrSrc (τ := Ty α) g)}
      {rest rest' : Spine Φ (Δ.snoc (instrTrg (τ := Ty α) g))} :
      Spine.Agree rest rest' → Spine.Agree (.step g a rest) (.step g a rest')

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
