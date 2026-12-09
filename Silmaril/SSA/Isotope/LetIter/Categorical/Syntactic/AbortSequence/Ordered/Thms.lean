module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered

/-! # Completeness of repaired LetIter refinement for substitution-closed theories

The repaired syntactic model of `abortEquiv_iff_repairedCategoricalValidity`
(`RepairedSynCat pe`, values `repairedValues pe`, types `typeModel pe`,
primitives `repairedInstructionModel pe`) carries the refinement preorder
`repairedOrder pe R` on its quotient homs. For every primitive theory `R`
closed under pure typed substitution (`SubstClosed`):

- `repairedOrder_laws`: all four `Ordered.Laws` hold. Monotone composition,
  left whiskering, copairing and iteration come from the `let₁`, `let₂`,
  `case` and `iter` congruences of `Refinement`, applied to the actual
  syntactic operations. The renamings they use (`underBinder`, `onNewest`) need
  `SubstClosed`.
- `repairedDenoteInSyntax_le_iff`: reflection. Two derivations are ordered
  in the syntactic model exactly when their terms are related by `Refinement`
  over `R` and `AbortSequence`. The proof packs the bound context into one
  variable and unpacks it again; both are pure substitutions, which again need
  `SubstClosed`.
- `repairedPrimitive_sound`: the syntactic model satisfies `R`.
- `refinement_iff_repairedOrderedValidity`: soundness and completeness.
  Refinement over `R` and `AbortSequence` is exactly ordered validity in the
  existing coherent model class at the signature universe, with each model's
  own lawful order and `R` holding in it. The syntactic model is the
  separating model.

Scope:
- The model class is the class of `RepairedCategoricalValidity`: objects and
  homs in the signature universe. For the locally small class with `Type 1`
  objects, see `refinement_iff_orderedLocallySmallValidity`.
- Primitive theories must be closed under pure typed substitution. Without
  this, composition in the one-variable syntactic category, which renames
  variables, need not be monotone.
-/

public section

universe u

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetIter.LocallyNameless (Derivation Refinement TypedRelation Tm)

variable {τ Φ ε : Type u} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
variable (pe : ε) {R : TypedRelation Empty Φ τ}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- The refinement order satisfies the ordered strong Elgot Freyd laws. -/
theorem repairedOrder_laws (hR : SubstClosed pe R) :
    letI := repairedOrder pe R
    Ordered.Laws (RepairedSynCat (τ := τ) (Φ := Φ) pe) :=
  OrderedProofs.laws pe hR

/-- **Reflection**: the syntactic order on denotations is repaired refinement. -/
theorem repairedDenoteInSyntax_le_iff (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    (repairedOrder pe R _ _).le (repairedDenoteInSyntax pe da) (repairedDenoteInSyntax pe db) ↔
      Refinement pe Γ₀ (repairedTheory R) β a b A :=
  OrderedProofs.denoteInSyntax_le_iff pe hR da db

/-- The syntactic ordered model satisfies the primitive refinements. -/
theorem repairedPrimitive_sound (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : R β a b A)
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    (repairedOrder pe R _ _).le (repairedDenoteInSyntax pe da) (repairedDenoteInSyntax pe db) :=
  OrderedProofs.primitive_sound pe hR h da db

/-- **Soundness and completeness** of repaired refinement for substitution-closed
primitive theories, at the signature universe. -/
theorem refinement_iff_repairedOrderedValidity (hR : SubstClosed pe R) {n : Nat}
    {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    Refinement pe Γ₀ (repairedTheory R) β a b A ↔ RepairedOrderedValidity pe R da db :=
  OrderedProofs.refinement_iff_orderedValidity pe hR da db

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic
