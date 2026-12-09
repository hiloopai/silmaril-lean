module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenCompleteness.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenCompleteness

/-! # Open LetCase refinement against all lawful models

Scope: open syntax over any name universe and any bound context, with closed
primitive theories pulled back to the free context `Γ` through typed pure
interpretations (`openTheory`). Models are those of `OpenModelValid`, which is
the closed `ModelValid` class with typing coherence also at the name universe
of `Γ`.

- `modelValid_of_refinement` (**soundness**, any closed `R`, any `Γ`): a
  model satisfying the typed instances of `R` satisfies each interpreted
  instance in `Γ`. Both sides of an interpreted instance precompose the same
  environment map (`denote_substAll_closed`), and precomposition is monotone.
  Direct ordered soundness does the rest.
- **`refinement_iff_modelValid`**: for a substitution-closed `R` and a
  name-resolved `Γ`,
  `Refinement pe Γ (openTheory pe R Γ) β a b A ↔ OpenModelValid pe R Γ β a b A`.
  The native model is one of the models, and `open_refinement_iff` reflects
  its order.
- **`closure_refinement_iff_modelValid`**: for an **arbitrary** closed `R`,
  `Refinement pe Γ (openTheory pe (SubstClosure pe R) Γ) β a b A ↔
  OpenModelValid pe R Γ β a b A`. The model side quantifies over models of
  `R` itself, not of its closure: a model of `R` satisfies the closure
  (`closure_valid`). As in the closed case, completeness is for the saturated
  relation.

Not covered here: arbitrary **open** primitive theories `R'` over names. They
need the semantic packing comparison at the packed environment. Erasing
unused slots and Elgot conservativity are also not covered.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Refinement Tm TypedRelation)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν] {R : TypedRelation Empty Φ τ}

/-- **Soundness of open refinement** over the pullback of any closed theory. -/
theorem open_modelValid_of_refinement {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ (openTheory pe R Γ) β a b A) :
    OpenModelValid pe R Γ β a b A :=
  OpenCompletenessProofs.modelValid_of_refinement pe h

/-- **Open LetCase refinement over a substitution-closed theory is sound and
complete for lawful ordered distributive Freyd models**, over a name-resolved
free context. -/
theorem open_refinement_iff_modelValid (hR : SubstClosed pe R) {Γ : Ctx ν τ}
    (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A) :
    Refinement pe Γ (openTheory pe R Γ) β a b A ↔ OpenModelValid pe R Γ β a b A :=
  OpenCompletenessProofs.refinement_iff_modelValid pe hR hΓ ha hb

/-- **Open LetCase refinement over the substitution closure of an arbitrary
closed theory is sound and complete for the lawful models of that theory.** -/
theorem open_closure_refinement_iff_modelValid {Γ : Ctx ν τ} (hΓ : NameResolved Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A) :
    Refinement pe Γ (openTheory pe (SubstClosure pe R) Γ) β a b A ↔
      OpenModelValid pe R Γ β a b A :=
  OpenCompletenessProofs.closure_refinement_iff_modelValid pe hΓ ha hb

end Silmaril.Isotope.LetCase.Syntactic
