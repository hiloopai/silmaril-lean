module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Named

/-! # Named validity of repaired LetCase is the ambient relation

At every free context over any name type, every bound context and every
signature over `Ty α` with all primitives effectful, `NamedValid` is exactly
repaired LetCase equality of the closings at the full closed context
(`namedValid_iff_ambient`). The proof closes the named LetIter judgment of the
embedded derivations, using that the named and closed model classes coincide
(#6776), and then uses closed LetCase completeness (#6781).

Native repaired equations at the named context are sound
(`namedValid_of_abortEquiv`) and migrate into the ambient relation. The
converse fails when the free context has a hidden slot of empty type; see
`Example.hidden_empty_valid` and `Example.hidden_empty_not_abortEquiv`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named

open LocallyNameless (AbortEquiv Derivation HasType Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Syntactic.NamedContext (freeSlots prepend)
open scoped LetSeq.StraightLine.Structural

universe w

variable {ν : Type w} [DecidableEq ν] {α Φ : Type} [HasTy Φ (Ty α)] {Γ : Ctx ν (Ty α)}
  {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

omit [HasTy Φ (Ty α)] in
/-- Closing commutes with the inclusion into LetIter. -/
theorem embed_closeTm (t : Tm ν Φ n) :
    Morphism.CaseIter.embed (closeTm Γ t) =
      LetIter.Semantics.Categorical.Syntactic.NamedContext.closeTm Γ (Morphism.CaseIter.embed t) :=
  NamedProofs.embed_closeTm t

/-- Closing preserves exact typing. -/
theorem closeHasType {t : Tm ν Φ n} (h : HasType Φ Γ β t A) :
    HasType Φ Γ₀ (prepend (freeSlots Γ) β) (closeTm Γ t) A :=
  NamedProofs.closeHasType h

/-- Soundness and completeness of the ambient relation for named validity. -/
theorem namedValid_iff_ambient {t u : Tm ν Φ n} (d : Derivation Φ Γ β t A)
    (e : Derivation Φ Γ β u A) : NamedValid d e ↔ Ambient Γ β t u A :=
  NamedProofs.namedValid_iff_ambient d e

/-- Native repaired equations at the named context are sound. -/
theorem namedValid_of_abortEquiv {t u : Tm ν Φ n} (d : Derivation Φ Γ β t A)
    (e : Derivation Φ Γ β u A) (h : AbortEquiv false Γ β t u A) : NamedValid d e :=
  NamedProofs.namedValid_of_abortEquiv d e h

/-- Native repaired equations migrate into the ambient relation. -/
theorem ambient_of_abortEquiv {t u : Tm ν Φ n} (h : AbortEquiv false Γ β t u A) :
    Ambient Γ β t u A := by
  obtain ⟨d⟩ := Derivation.ofHasType h.hasType.1
  obtain ⟨e⟩ := Derivation.ofHasType h.hasType.2
  exact (namedValid_iff_ambient d e).mp (namedValid_of_abortEquiv d e h)

/-- Exactly typed terms in the named context. -/
abbrev Typed (Φ : Type) [HasTy Φ (Ty α)] (Γ : Ctx ν (Ty α)) {n : Nat} (β : BoundCtx (Ty α) n)
    (A : Ty α) := {t : Tm ν Φ n // HasType Φ Γ β t A}

/-- The ambient relation as a setoid on exactly typed terms. -/
def ambientSetoid (Φ : Type) [HasTy Φ (Ty α)] (Γ : Ctx ν (Ty α)) {n : Nat}
    (β : BoundCtx (Ty α) n) (A : Ty α) : Setoid (Typed Φ Γ β A) where
  r t u := Ambient Γ β t.val u.val A
  iseqv := ⟨fun t => LocallyNameless.Refinement.refl (closeHasType t.prop), AbortEquiv.symm,
    LocallyNameless.Refinement.trans⟩

/-- Equal ambient classes are exactly named validity. -/
theorem ambient_class_eq_iff {t u : Typed Φ Γ β A} (d : Derivation Φ Γ β t.val A)
    (e : Derivation Φ Γ β u.val A) :
    Quotient.mk (ambientSetoid Φ Γ β A) t = Quotient.mk _ u ↔ NamedValid d e :=
  Quotient.eq.trans (namedValid_iff_ambient d e).symm

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named
