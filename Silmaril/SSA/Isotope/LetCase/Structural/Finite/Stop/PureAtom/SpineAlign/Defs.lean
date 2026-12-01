module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Defs

/-! # Inhabited replies of a request spine

`sp.ReplyInhabited` says every reply type along the spine has a value in the
separating model. Without it, two programs can agree because some reply can
never arrive, even though their later requests differ. Spine alignment
therefore assumes it.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- Every reply type of the spine is inhabited. -/
def Spine.ReplyInhabited : {n : Nat} → {Δ : BoundCtx (Ty α) n} → Spine Φ Δ → Prop
  | _, _, .done => True
  | _, _, .step g _ rest => Nonempty (CVal α Φ (instrTrg (τ := Ty α) g)) ∧ rest.ReplyInhabited

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
