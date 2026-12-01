module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Ambient.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible.Thms

/-! # The ambient quotient is complete for named validity

At every free context and name type, ambient class equality is exactly the
unchanged `Named.Valid` (`ofTermAmbient_eq_iff_valid`). The model classes agree:
a model is typing coherent for a name type exactly when it is for anonymous
contexts (`NamedContext.typingCoherent_iff_empty`), so every model admitted at
`Γ` is admitted for the closed judgment.

`Named.setoid` refines the ambient relation (`toAmbient`). They agree when
every hidden slot has a pure inhabitant, in particular when every slot is
visible. At the hidden empty slot of `Named.Hidden` the refinement is strict.
-/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named

open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.NamedContext
  (AllSlotsVisible closeTm)

universe w

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {ν : Type w} [DecidableEq ν] (pe : ε) {Γ : Ctx ν τ}
  {n : Nat} {β : BoundCtx τ n} {A : τ} {e : ε}
  {a b : Term Φ Γ β A e}

/-- The ambient relation is the existing abort-sequencing relation between the
closings, at the full closed context. -/
theorem ambient_iff_abortEquiv :
    (ambientSetoid pe Γ β A e).r a b ↔
      AbortEquiv pe (Ctx.nil : Ctx Empty τ) (closedCtx Γ β) (closeTm Γ a.val) (closeTm Γ b.val) A :=
  Quotient.eq

theorem ofTermAmbient_eq_iff :
    ofTermAmbient pe a = ofTermAmbient pe b ↔
      CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b) :=
  Quotient.eq

@[simp] theorem toAmbient_ofTerm (a : Term Φ Γ β A e) :
    toAmbient pe (ofTerm pe a) = ofTermAmbient pe a :=
  rfl

@[simp] theorem ambientClose_ofTermAmbient (a : Term Φ Γ β A e) :
    ambientClose pe (ofTermAmbient pe a) = CategoricalEquations.ofTerm pe (closeTerm a) :=
  rfl

/-- Ambient classes embed in the closed classes at the full closed context. -/
theorem ambientClose_injective :
    Function.Injective (ambientClose (Φ := Φ) pe (Γ := Γ) (β := β) (A := A) (e := e)) := by
  intro c d
  induction c, d using Quotient.inductionOn₂
  exact fun h => Quotient.sound h

/-- Migration: equal named classes have equal ambient classes. -/
theorem ofTermAmbient_eq_of_ofTerm_eq (h : ofTerm pe a = ofTerm pe b) :
    ofTermAmbient pe a = ofTermAmbient pe b :=
  congrArg (toAmbient pe) h

/-- Migration from the historical exact relation. -/
theorem ofTermAmbient_eq_of_equiv (h : Equiv pe Γ β a.val b.val A) :
    ofTermAmbient pe a = ofTermAmbient pe b :=
  ofTermAmbient_eq_of_ofTerm_eq pe (ofTerm_eq_of_equiv pe h)

theorem toAmbient_surjective :
    Function.Surjective (toAmbient (Φ := Φ) pe (Γ := Γ) (β := β) (A := A) (e := e)) :=
  Quotient.ind fun a => ⟨ofTerm pe a, rfl⟩

/-- Soundness and completeness of the ambient quotient for the unchanged
named validity, at every free context and name type. -/
theorem ofTermAmbient_eq_iff_valid : ofTermAmbient pe a = ofTermAmbient pe b ↔ Valid pe a b :=
  (ofTermAmbient_eq_iff pe).trans (valid_iff_closeTerm_eq pe).symm

/-- With every hidden slot inhabited, the named and ambient quotients agree. -/
theorem ofTermAmbient_eq_iff_ofTerm_eq (inhabited : HiddenSlotsInhabited Φ pe Γ) :
    ofTermAmbient pe a = ofTermAmbient pe b ↔ ofTerm pe a = ofTerm pe b :=
  (ofTermAmbient_eq_iff_valid pe).trans (ofTerm_eq_iff_valid_of_hiddenSlotsInhabited pe inhabited).symm

theorem toAmbient_injective (inhabited : HiddenSlotsInhabited Φ pe Γ) :
    Function.Injective (toAmbient (Φ := Φ) pe (Γ := Γ) (β := β) (A := A) (e := e)) := by
  intro c d
  induction c, d using Quotient.inductionOn₂
  exact (ofTermAmbient_eq_iff_ofTerm_eq pe inhabited).mp

/-- With every slot visible, the named and ambient quotients agree. -/
theorem toAmbient_injective_of_visible (visible : AllSlotsVisible Γ) :
    Function.Injective (toAmbient (Φ := Φ) pe (Γ := Γ) (β := β) (A := A) (e := e)) :=
  toAmbient_injective pe (hiddenSlotsInhabited_of_visible pe visible)

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named
