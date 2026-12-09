module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Identify.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Ordered.Identify

/-! # Ordered Elgot conservativity for primitive-identification theories

Scope:
- Closed syntax (names `Empty`), any bound context.
- Types `Ty α`, all primitives effectful, purity test `false`. This is the
  setting of #7938's empty-theory conservativity (`Stop.abortEquiv_iff_valid_empty`).
- The theory `identTheory c` of a `Collapse c`, an idempotent type-preserving
  renaming of primitives. It identifies each primitive with its representative,
  is nonempty when there is a primitive, and is closed under bound substitution
  (`identTheory_bsubst`).

Results:
- `refinement_iff_valid`: native LetCase refinement over `identTheory c` is
  **exactly** validity of the embedded derivations in the locally small ordered
  strong Elgot class of models of the embedded theory. This is ordered
  conservativity of the Elgot class over LetCase for this theory. It is proved
  from the Elgot side, not by quantifying over the larger Freyd class.
- `refinement_iff_collapse`: refinement is repaired equality of the collapsed
  terms.

Method: the collapse is a signature map. It sends every instance of the
substitution closure of the embedded theory to a diagonal pair, so compiled
refinement collapses to compiled refinement over the empty theory, and
#7938's conservativity applies. A term and its collapse refine each other.

Not covered: **directed** theories. An identification theory is symmetric.
For a directed primitive theory such as `op f t ⊑ op g t`, collapsing gives
only a necessary condition. Conservativity there needs an order-reflecting
separator in the ordered Elgot class satisfying the theory. The ordered
pending-request trace model of `Directed` satisfies one such inequality and
reflects it at every bound context (`Finite.Stop.refinement_iff_valid`).
-/

public section

namespace Silmaril.Isotope.LetCase.Ordered.Identify

open Silmaril.Isotope.LetCase.LocallyNameless (AbortEquiv Derivation Refinement Tm)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

/-- The identification theory is closed under arbitrary bound substitution. -/
theorem identTheory_bsubst (c : Collapse (α := α) Φ) {n m : Nat}
    {β : BoundCtx (Ty α) n} {β' : BoundCtx (Ty α) m} {a b : Tm Empty Φ n} {A : Ty α}
    (σ : Fin n → Tm Empty Φ m) (h : identTheory c β a b A) :
    identTheory c β' (Tm.bsubst σ a) (Tm.bsubst σ b) A :=
  IdentifyProofs.identTheory_bsubst c σ h

/-- **Ordered Elgot conservativity for an identification theory**: native
refinement is exactly validity in the ordered strong Elgot class. -/
theorem refinement_iff_valid (c : Collapse (α := α) Φ) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    Refinement false Γ₀ (caseTheory (identTheory c)) Γ t u A ↔
      OrderedLocallySmallValidity false (embedTheory (identTheory c))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => valid_of_refinement false h d e, IdentifyProofs.refinement_of_valid c d e⟩

/-- Refinement over an identification theory is repaired equality of the
collapsed terms. -/
theorem refinement_iff_collapse (c : Collapse (α := α) Φ) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    Refinement false Γ₀ (caseTheory (identTheory c)) Γ t u A ↔
      AbortEquiv false Γ₀ Γ (collapse c t) (collapse c u) A :=
  IdentifyProofs.refinement_iff_collapse c d e

end Silmaril.Isotope.LetCase.Ordered.Identify
