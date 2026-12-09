module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
public import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.Closure

/-! # Proofs: compiled LetCase refinement in ordered strong Elgot models -/

public section

namespace Silmaril.Isotope.LetCase.Ordered.OrderedProofs

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation HasType Refinement TypedRelation Tm)
open LetIter.Semantics.Categorical.Syntactic (repairedTheory)
open LetIter.Semantics.Categorical.Ordered (substClosure OrderedLocallySmallValidity)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {R : TypedRelation Empty Φ τ}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- LetCase refinement maps to refinement of the embedded LetIter programs. -/
theorem compiled_of_refinement {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ (caseTheory R) β a b A) :
    LetIter.LocallyNameless.Refinement pe Γ₀ (repairedTheory (substClosure pe (embedTheory R))) β
      (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b) A := by
  have typed : Refinement pe Γ₀
      (fun γ x y B => caseTheory R γ x y B ∧ HasType Φ Γ₀ γ x B ∧ HasType Φ Γ₀ γ y B) β a b A :=
    Refinement.bind (fun r hx hy => .primitive ⟨r, hx, hy⟩ hx hy) h
  exact Morphism.CaseIter.embed_refinement
    (fun ⟨r, hx, hy⟩ => r.elim
      (fun r => Or.inl (LetIter.Semantics.Categorical.Ordered.ClosureProofs.subset pe ⟨_, _, r, rfl, rfl⟩
        (Morphism.CaseIter.embed_hasType hx) (Morphism.CaseIter.embed_hasType hy)))
      (fun s => Or.inr s.toLetIter)) typed

/-- Compiled refinement is exactly ordered validity of the embedded programs. -/
theorem compiled_iff {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    LetIter.LocallyNameless.Refinement pe Γ₀ (repairedTheory (substClosure pe (embedTheory R))) β
        (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b) A ↔
      OrderedLocallySmallValidity pe (embedTheory R)
        (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db) :=
  LetIter.Semantics.Categorical.Ordered.ClosureProofs.refinement_iff pe _ _

/-- Native LetCase refinement is sound in the ordered strong Elgot class, read
through the inclusion. -/
theorem valid_of_refinement {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ (caseTheory R) β a b A)
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    OrderedLocallySmallValidity pe (embedTheory R)
      (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db) :=
  (compiled_iff pe da db).1 (compiled_of_refinement pe h)

end Silmaril.Isotope.LetCase.Ordered.OrderedProofs

namespace Silmaril.Isotope.LetCase.Ordered.OrderedProofs.Stop

open Silmaril.Isotope.LetCase.LocallyNameless (AbortEquiv Derivation TypedRelation Tm)
open LetIter.Semantics.Categorical.Syntactic (repairedTheory)
open LetIter.Semantics.Categorical.Ordered (substClosure)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

/-- Conservativity for the empty theory, from the existing equational
conservativity `Finite.Stop.abortEquiv_of_letIter_general`. -/
theorem conservative_empty {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (h : LetIter.LocallyNameless.Refinement false Γ₀
      (repairedTheory (substClosure false (embedTheory (emptyCase (τ := Ty α) (Φ := Φ))))) Γ
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A) :
    AbortEquiv false Γ₀ Γ t u A := by
  refine Structural.Finite.Stop.abortEquiv_of_letIter_general d e ?_
  refine LetIter.LocallyNameless.Refinement.monotone (fun r => ?_) h
  rcases r with ⟨_, _, _, _, _, ⟨_, _, hab, _⟩, _⟩ | s
  · exact hab.elim
  · exact s

/-- For the empty theory, repaired LetCase equivalence is exactly ordered
validity of the embedded programs in the ordered strong Elgot class. -/
theorem abortEquiv_iff_valid_empty {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    AbortEquiv false Γ₀ Γ t u A ↔
      LetIter.Semantics.Categorical.Ordered.OrderedLocallySmallValidity false
        (embedTheory (emptyCase (τ := Ty α) (Φ := Φ)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => valid_of_refinement false (h.monotone fun s => Or.inr s) d e,
    fun h => conservative_empty d e ((compiled_iff false d e).2 h)⟩

end Silmaril.Isotope.LetCase.Ordered.OrderedProofs.Stop
