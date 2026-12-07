module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictReverse

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse

open Cat

/-- Actual rooted terms, not an independently compiled substitute, evaluate to
true when their structural queue joins and composed source interpretations check. -/
theorem holds_of_checks (c : CatSource.Capture) (en : Enumerator.Capture) (x : Extension)
    (link : indexed c en = true) (checked : proveTemplates c x = true) : Holds c x :=
  checkedTemplates c en x link checked

/-- This graph-derived clock increases on every live source edge; it makes no
claim about the numeric choices in a forward model receipt. -/
theorem rank_of_build {n : Nat} (η : Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n) (x : Extension)
    (built : build η e inverse = some x) (source : RC11.OrdinaryChecks η) {a b : V}
    (edge : (RC11.sbRf η).Holds (e a) (e b)) : x.noThinAirClock a < x.noThinAirClock b :=
  constructedRank η e inverse x built source edge

theorem psc_of_build {n : Nat} (η : Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n) (x : Extension)
    (built : build η e inverse = some x) (a b : V) : (RC11.matrix η "psc").guard η.active (e a) (e b) = false :=
  sourcePsc η e inverse x built a b

/-- A source-driven interpretation of the 90 ordinary and 108 PSC roots.
The structural and algebra checks are separate hypotheses. They cover neither
other defining roots nor the full non-CAT SMT queue or the `race` flag. -/
theorem extension_of_checks {n : Nat} (η : Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n)
    (c : CatSource.Capture) (en : Enumerator.Capture) (x : Extension)
    (built : build η e inverse = some x) (link : indexed c en = true) (checked : proveTemplates c x = true) :
    ∃ y, build η e inverse = some y ∧ Holds c y :=
  ⟨x,built,holds_of_checks c en x link checked⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse
