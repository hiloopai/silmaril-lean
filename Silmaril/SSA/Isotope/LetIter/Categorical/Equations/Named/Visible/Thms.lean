module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible

/-! # Named equations through the selected slots

The named quotient at any free context `Γ` is the named quotient at
`visibleCtx Γ`, by the identity on terms. There every slot is visible, so class
equality is exactly validity at the factored context
(`ofTerm_eq_iff_valid_toVisible`), with no premise on `Γ`.

Validity at the factored context implies validity at `Γ`. The converse, and
with it completeness of the existing `Named.Valid` at `Γ`, holds when every
hidden slot has a type inhabited by a pure term (`HiddenSlotsInhabited`). It
fails in general: see `Named.Hidden`, where a hidden slot of empty type makes
every admitted model identify `inl ()` and `inr ()`.
-/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named

open CategoryTheory
open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.NamedContext
  (AllSlotsVisible prepend freeSlots closeTm closeDerivation denote_eq_iff_closed)

universe w u v r

section Context

variable {ν : Type w} [DecidableEq ν] {τ : Type u}

/-- Factoring keeps lookup. -/
theorem lookup_visibleCtx (Γ : Ctx ν τ) (y : ν) : (visibleCtx Γ).lookup y = Γ.lookup y :=
  VisibleProofs.lookup_visibleCtx Γ y

/-- Erasing a name hides it and keeps every other lookup. -/
theorem lookup_eraseName (x y : ν) (Γ : Ctx ν τ) :
    (eraseName x Γ).lookup y = if y = x then none else Γ.lookup y :=
  VisibleProofs.lookup_eraseName x y Γ

/-- Every slot of the factored context is selected by its name. -/
theorem visibleCtx_visible (Γ : Ctx ν τ) : AllSlotsVisible (visibleCtx Γ) :=
  VisibleProofs.visibleCtx_visible Γ

end Context

section Transport

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ν : Type w} [DecidableEq ν]
  {Γ Δ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}

/-- Exact typing depends on the free context only through lookup. -/
theorem hasType_of_lookup (hl : ∀ x, Γ.lookup x = Δ.lookup x) {t : Tm ν Φ n} {A : τ}
    (h : HasType Φ Γ β t A) : HasType Φ Δ β t A :=
  VisibleProofs.hasType_of_lookup hl h

/-- Repaired equations depend on the free context only through lookup. -/
theorem abortEquiv_of_lookup {ε : Type r} [HasEff Φ ε] {pe : ε}
    (hl : ∀ x, Γ.lookup x = Δ.lookup x) {a b : Tm ν Φ n} {A : τ}
    (h : AbortEquiv pe Γ β a b A) : AbortEquiv pe Δ β a b A :=
  VisibleProofs.abortEquiv_of_lookup hl h

end Transport

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {ν : Type w} [DecidableEq ν] (pe : ε) {Γ : Ctx ν τ}
  {n : Nat} {β : BoundCtx τ n} {A : τ} {e : ε}
  {a b : Term Φ Γ β A e}

section Typed

/-- The same raw term, typed in the factored context. -/
@[expose] def toVisible (a : Term Φ Γ β A e) : Term Φ (visibleCtx Γ) β A e :=
  ⟨a.val, hasType_of_lookup (fun x => (lookup_visibleCtx Γ x).symm) a.prop.1, a.prop.2⟩

/-- The same raw term, typed back in the original context. -/
@[expose] def ofVisible (a : Term Φ (visibleCtx Γ) β A e) : Term Φ Γ β A e :=
  ⟨a.val, hasType_of_lookup (lookup_visibleCtx Γ) a.prop.1, a.prop.2⟩

/-- Typed terms at `Γ` and at its factored context coincide. -/
@[expose] def visibleTermEquiv : Term Φ Γ β A e ≃ Term Φ (visibleCtx Γ) β A e where
  toFun := toVisible
  invFun := ofVisible
  left_inv _ := rfl
  right_inv _ := rfl

/-- Named classes at `Γ` and at its factored context coincide. -/
@[expose] def visibleClassEquiv : Class (Φ := Φ) pe Γ β A e ≃ Class (Φ := Φ) pe (visibleCtx Γ) β A e :=
  Quotient.congr visibleTermEquiv fun _ _ =>
    ⟨abortEquiv_of_lookup fun x => (lookup_visibleCtx Γ x).symm,
      abortEquiv_of_lookup (lookup_visibleCtx Γ)⟩

@[simp] theorem toVisible_val (a : Term Φ Γ β A e) : (toVisible a).val = a.val :=
  rfl

@[simp] theorem visibleClassEquiv_ofTerm (a : Term Φ Γ β A e) :
    visibleClassEquiv pe (ofTerm pe a) = ofTerm pe (toVisible a) :=
  rfl

/-- Equal named classes are exactly equal classes at the factored context. -/
theorem ofTerm_eq_iff_toVisible :
    ofTerm pe a = ofTerm pe b ↔ ofTerm pe (toVisible a) = ofTerm pe (toVisible b) :=
  (visibleClassEquiv pe).apply_eq_iff_eq.symm

end Typed

section Validity

/-- At every free context, named class equality is validity at the factored
context. No visibility premise is needed. -/
theorem ofTerm_eq_iff_valid_toVisible :
    ofTerm pe a = ofTerm pe b ↔ Valid pe (toVisible a) (toVisible b) :=
  (ofTerm_eq_iff_toVisible pe).trans (ofTerm_eq_iff_valid pe (visibleCtx_visible Γ))

/-- Validity at the factored context implies validity at `Γ`. -/
theorem valid_of_valid_toVisible (h : Valid pe (toVisible a) (toVisible b)) : Valid pe a b :=
  sound pe ((ofTerm_eq_iff_valid_toVisible pe).mpr h)

/-- Completeness at `Γ` when every hidden slot has a pure inhabitant. -/
theorem complete_of_hiddenSlotsInhabited (inhabited : HiddenSlotsInhabited Φ pe Γ)
    (h : Valid pe a b) : ofTerm pe a = ofTerm pe b :=
  Quotient.sound (VisibleProofs.abortEquiv_of_closed inhabited a.prop.1 b.prop.1
    (Quotient.exact (CategoricalEquations.complete pe (valid_closeTerm pe h))))

/-- With every hidden slot inhabited, validity at `Γ` and at its factored
context agree. -/
theorem valid_iff_valid_toVisible (inhabited : HiddenSlotsInhabited Φ pe Γ) :
    Valid pe a b ↔ Valid pe (toVisible a) (toVisible b) :=
  ⟨fun h => (ofTerm_eq_iff_valid_toVisible pe).mp (complete_of_hiddenSlotsInhabited pe inhabited h),
    valid_of_valid_toVisible pe⟩

theorem ofTerm_eq_iff_valid_of_hiddenSlotsInhabited (inhabited : HiddenSlotsInhabited Φ pe Γ) :
    ofTerm pe a = ofTerm pe b ↔ Valid pe a b :=
  ⟨sound pe, complete_of_hiddenSlotsInhabited pe inhabited⟩

omit [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε] in
/-- Every slot visible: nothing is hidden. -/
theorem hiddenSlotsInhabited_of_visible (visible : AllSlotsVisible Γ) :
    HiddenSlotsInhabited Φ pe Γ :=
  fun i hidden => ((visible i).elim fun x hx => hidden x hx).elim

end Validity

section Anonymous

variable {Γ : Ctx Empty τ} {a b : Term Φ Γ β A e}

/-- With no names, every model admitted at `Γ` is admitted for the closed
judgment, so equal closed classes give validity at `Γ`, hidden slots included. -/
theorem valid_of_closeTerm_eq
    (h : CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b)) :
    Valid pe a b := by
  intro da db V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
  exact (denote_eq_iff_closed J M da db).mpr (CategoricalEquations.sound pe h
    (closeDerivation da) (closeDerivation db) J M coherent shared pureInstr)

/-- With no names, named validity is exactly the closed class equality. -/
theorem valid_iff_closeTerm_eq :
    Valid pe a b ↔
      CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b) :=
  ⟨fun h => CategoricalEquations.complete pe (valid_closeTerm pe h), valid_of_closeTerm_eq pe⟩

end Anonymous

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named
