module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Separation.Defs
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Defs
public import Silmaril.SSA.Isotope.LetSeq.StraightLine.Structural.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Ordered

/-! # Compiled LetCase refinement in ordered strong Elgot models

A LetCase primitive theory `R` (arbitrary, not necessarily closed under
substitution), with LetCase abort sequencing (`caseTheory R`):

- `compiled_of_refinement`: native LetCase `Refinement` over `caseTheory R`
  maps along the existing inclusion `Morphism.CaseIter.embed`
  (`embed_refinement`) to LetIter refinement of the embedded programs over the
  substitution closure of `embedTheory R` and `AbortSequence`. Primitive steps
  use their typing, and abort sequencing maps to its LetIter counterpart.
- `compiled_iff`: this compiled refinement is exactly ordered validity of the
  embedded derivations in the locally small ordered strong Elgot class of
  models of `embedTheory R` (`refinement_substClosure_iff`).
- `valid_of_refinement`: hence native LetCase refinement is sound for that
  class.

Scope:
- The model class is the ordered strong Elgot subclass, read through the
  inclusion. It is not the class of all ordered distributive premonoidal
  (Freyd) models, which interpret LetCase without iteration. Soundness there
  would need LetCase equational soundness in distributive Freyd models without
  `Iteration`. Main proves the LetCase continuation law (`denote_bindLetCase`)
  but has no full LetCase soundness theorem there.
- Native LetCase refinement completeness (the converse of
  `compiled_of_refinement`) is conservativity of compiled refinement over LetCase
  refinement. For the empty theory it follows from main's equational
  conservativity (`Stop.abortEquiv_iff_valid_empty`, all primitives effectful,
  free type codes, purity test `false`). For the nonempty, symmetric
  primitive-identification theories it holds by signature collapse
  (`Identify.refinement_iff_valid`). For directed nonempty theories it is open.
-/

public section

namespace Silmaril.Isotope.LetCase.Ordered

open Silmaril.Isotope.LetCase.LocallyNameless (AbortEquiv Derivation Refinement TypedRelation Tm)
open LetIter.Semantics.Categorical.Syntactic (repairedTheory)
open LetIter.Semantics.Categorical.Ordered (substClosure OrderedLocallySmallValidity)

section General

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {R : TypedRelation Empty Φ τ}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Native LetCase refinement maps to compiled refinement. -/
theorem compiled_of_refinement {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ (caseTheory R) β a b A) :
    LetIter.LocallyNameless.Refinement pe Γ₀ (repairedTheory (substClosure pe (embedTheory R))) β
      (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b) A :=
  OrderedProofs.compiled_of_refinement pe h

/-- **Compiled LetCase refinement** is exactly ordered validity of the embedded
programs in the ordered strong Elgot class. -/
theorem compiled_iff {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    LetIter.LocallyNameless.Refinement pe Γ₀ (repairedTheory (substClosure pe (embedTheory R))) β
        (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b) A ↔
      OrderedLocallySmallValidity pe (embedTheory R)
        (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db) :=
  OrderedProofs.compiled_iff pe da db

/-- Native LetCase refinement is sound in the ordered strong Elgot class. -/
theorem valid_of_refinement {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ (caseTheory R) β a b A)
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    OrderedLocallySmallValidity pe (embedTheory R)
      (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db) :=
  OrderedProofs.valid_of_refinement pe h da db

end General

namespace Stop

open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- For the empty theory, repaired LetCase equivalence is exactly ordered
validity of the embedded programs in the ordered strong Elgot class. -/
theorem abortEquiv_iff_valid_empty {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) Γ t A) (e : Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) Γ u A) :
    AbortEquiv false (Ctx.nil : Ctx Empty (Ty α)) Γ t u A ↔
      OrderedLocallySmallValidity false (embedTheory (emptyCase (τ := Ty α) (Φ := Φ)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  OrderedProofs.Stop.abortEquiv_iff_valid_empty d e

end Stop

end Silmaril.Isotope.LetCase.Ordered
