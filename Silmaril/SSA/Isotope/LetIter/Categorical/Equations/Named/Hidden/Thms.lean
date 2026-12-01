module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Hidden.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Ambient.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Equations.Named.Hidden

/-! # Named validity is incomplete at a hidden empty slot

`left` and `right` are valid at `hiddenCtx`: once the hidden slot is absorbed
as a bound variable, the existing empty-initiality axiom equates them, and
every admitted model at `hiddenCtx` is admitted for that closed judgment. They
are not related by the repaired equations at `hiddenCtx`, which agree with
those at the empty context, and a direct interaction-tree evaluation separates
`inl ()` from `inr ()` there.

So projecting the environment onto the selected slots does not reflect
validity when a dropped slot has empty denotation, and `Named.complete` cannot
drop its visibility premise. The sufficient condition
`HiddenSlotsInhabited` fails here. The endpoints have equal ambient classes, so
the migration `toAmbient` from the named quotient is strict.
-/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.Hidden

open Silmaril.Isotope.LetIter.Semantics.Categorical.AbortCounterexample (signature)
open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.NamedContext (AllSlotsVisible)

local instance : HasTy Bool (Ty Empty) := signature.hasTy
local instance : HasEff Bool Bool := signature.hasEff
local instance : EffectIteration Bool := EffectIteration.complete Bool

/-- No name selects the slot. -/
theorem hiddenCtx_not_visible : ¬ AllSlotsVisible hiddenCtx :=
  fun visible => (visible ⟨0, Nat.zero_lt_one⟩).elim fun x _ => x.elim

/-- Dropping the hidden slot leaves the empty context. -/
theorem visibleCtx_hiddenCtx : visibleCtx hiddenCtx = .nil :=
  rfl

/-- The endpoints are valid at the hidden context. -/
theorem valid : Valid false left right :=
  valid_of_closeTerm_eq false (Quotient.sound HiddenProofs.closed_eq)

/-- The endpoints have distinct named classes. -/
theorem ofTerm_ne : ofTerm false left ≠ ofTerm false right :=
  fun h => HiddenProofs.nil_ne (abortEquiv_of_lookup (fun x => x.elim) (Quotient.exact h))

/-- Validity at the hidden context does not reflect into class equality. -/
theorem valid_and_ofTerm_ne : Valid false left right ∧ ofTerm false left ≠ ofTerm false right :=
  ⟨valid, ofTerm_ne⟩

/-- Validity does not transfer to the factored context. -/
theorem not_valid_toVisible : ¬ Valid false (toVisible left) (toVisible right) :=
  fun h => ofTerm_ne ((ofTerm_eq_iff_valid_toVisible false).mpr h)

/-- The hidden empty slot has no pure inhabitant. -/
theorem not_hiddenSlotsInhabited : ¬ HiddenSlotsInhabited Bool false hiddenCtx :=
  fun inhabited => ofTerm_ne (complete_of_hiddenSlotsInhabited false inhabited valid)

/-- The endpoints have equal ambient classes. -/
theorem ofTermAmbient_eq : ofTermAmbient false left = ofTermAmbient false right :=
  (ofTermAmbient_eq_iff_valid false).mpr valid

/-- The named quotient is strictly finer than the ambient one here. -/
theorem not_toAmbient_injective :
    ¬ Function.Injective
      (toAmbient (Φ := Bool) false (Γ := hiddenCtx) (β := .nil) (A := bool) (e := false)) :=
  fun injective => ofTerm_ne (injective ofTermAmbient_eq)

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.Hidden
