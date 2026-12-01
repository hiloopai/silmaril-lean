module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms
import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Equations.Named

/-! # Soundness, completeness and closing for named LetIter equations

Soundness and the closing comparison hold at every free context. Completeness
assumes `AllSlotsVisible Γ`: native lookup reaches every slot, so no slot is
anonymous or shadowed. Under that premise `classEquiv` identifies the named
quotient with the empty-free-context quotient of
`Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms`.
-/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic (RepairedNamedLocallySmallValidity)
open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.NamedContext
  (AllSlotsVisible SlotNames closeTm closeDerivation closeEnvIso visible_slotNames denote_close
    nameIndexedSlots nameIndexedSlots_visible denote_eq_iff_closed typingCoherent_empty_of_named)

universe w u₁ u₂ v₁ v₂

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {ν : Type w} [DecidableEq ν] (pe : ε) {Γ : Ctx ν τ}
  {n : Nat} {β : BoundCtx τ n} {A : τ} {e : ε}
  {a b : Term Φ Γ β A e}

section Interface

/-- At the empty free context the named classes are the existing classes. -/
theorem class_nil :
    Class (Φ := Φ) pe (Ctx.nil : Ctx Empty τ) β A e = CategoricalEquations.Class (Φ := Φ) pe β A e :=
  rfl

/-- At the empty free context named validity is the existing validity. -/
theorem valid_nil_iff {a b : Term Φ (Ctx.nil : Ctx Empty τ) β A e} :
    Valid pe a b ↔ CategoricalEquations.Valid pe a b :=
  Iff.rfl

/-- A derivation in the historical exact theory relates the named classes. -/
theorem ofTerm_eq_of_equiv (h : Equiv pe Γ β a.val b.val A) : ofTerm pe a = ofTerm pe b :=
  Quotient.sound (.equiv h)

end Interface

section Closing

@[simp] theorem closeTerm_val (a : Term Φ Γ β A e) :
    (closeTerm a).val = closeTm Γ a.val :=
  rfl

@[simp] theorem closeClass_ofTerm (a : Term Φ Γ β A e) :
    closeClass pe (ofTerm pe a) = CategoricalEquations.ofTerm pe (closeTerm a) :=
  rfl

@[simp] theorem reopenClass_ofTerm {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    (t : Term Φ (Ctx.nil : Ctx Empty τ) (closedCtx Γ β) A e) :
    reopenClass pe slots (CategoricalEquations.ofTerm pe t) = ofTerm pe (reopenTerm slots t) :=
  rfl

/-- Reopening is a retraction of closing on typed terms. -/
@[simp] theorem reopenTerm_closeTerm {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    (a : Term Φ Γ β A e) : reopenTerm slots (closeTerm a) = a :=
  (termEquiv slots).left_inv a

/-- Closing is a retraction of reopening on typed terms. -/
@[simp] theorem closeTerm_reopenTerm {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    (t : Term Φ (Ctx.nil : Ctx Empty τ) (closedCtx Γ β) A e) : closeTerm (reopenTerm slots t) = t :=
  (termEquiv slots).right_inv t

theorem closeTerm_injective (visible : AllSlotsVisible Γ) :
    Function.Injective (closeTerm (Φ := Φ) (Γ := Γ) (β := β) (A := A) (e := e)) := by
  obtain ⟨names, slots⟩ := visible_slotNames visible
  exact (termEquiv slots).injective

theorem closeClass_injective (visible : AllSlotsVisible Γ) :
    Function.Injective (closeClass (Φ := Φ) pe (Γ := Γ) (β := β) (A := A) (e := e)) := by
  obtain ⟨names, slots⟩ := visible_slotNames visible
  exact (classEquiv pe slots).injective

/-- Equal named classes have equal closed classes, at every free context. -/
theorem ofTerm_closeTerm_eq (h : ofTerm pe a = ofTerm pe b) :
    CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b) :=
  congrArg (closeClass pe) h

/-- With every slot visible, closing reflects class equality as well. -/
theorem ofTerm_eq_iff_closeTerm (visible : AllSlotsVisible Γ) :
    ofTerm pe a = ofTerm pe b ↔
      CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b) :=
  ⟨ofTerm_closeTerm_eq pe, fun h => closeClass_injective pe visible h⟩

end Closing

section Validity

/-- Class equality implies validity in every admitted model, at every free
context. -/
theorem sound (h : ofTerm pe a = ofTerm pe b) : Valid pe a b := by
  intro da db V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
  exact denote_eq_of_abortClass_eq J M coherent shared pureInstr da db h

/-- Validity reflects into class equality when every slot is visible. -/
theorem complete (visible : AllSlotsVisible Γ) (h : Valid pe a b) : ofTerm pe a = ofTerm pe b := by
  obtain ⟨da⟩ := Derivation.ofHasType a.prop.1
  obtain ⟨db⟩ := Derivation.ofHasType b.prop.1
  exact (abortClass_eq_iff_repairedNamedLocallySmallValidity pe visible da db).mpr (h da db)

/-- Soundness and completeness at a free context whose slots are all visible,
at every common effect bound and bound context. -/
theorem ofTerm_eq_iff_valid (visible : AllSlotsVisible Γ) : ofTerm pe a = ofTerm pe b ↔ Valid pe a b :=
  ⟨sound pe, complete pe visible⟩

/-- Validity agrees with the existing model predicate at any exact derivations. -/
theorem valid_iff_repairedNamedLocallySmallValidity (visible : AllSlotsVisible Γ)
    (da : Derivation Φ Γ β a.val A) (db : Derivation Φ Γ β b.val A) :
    Valid pe a b ↔ RepairedNamedLocallySmallValidity pe da db :=
  (ofTerm_eq_iff_valid pe visible).symm.trans
    (abortClass_eq_iff_repairedNamedLocallySmallValidity pe visible da db)

/-- Contexts named by insertion position satisfy the visibility premise. -/
theorem ofTerm_eq_iff_valid_nameIndexedSlots {types : List τ}
    {a b : Term Φ (nameIndexedSlots types) β A e} : ofTerm pe a = ofTerm pe b ↔ Valid pe a b :=
  ofTerm_eq_iff_valid pe (nameIndexedSlots_visible types)

/-- Closing preserves validity at every free context. -/
theorem valid_closeTerm (h : Valid pe a b) :
    CategoricalEquations.Valid pe (closeTerm a) (closeTerm b) :=
  Proofs.valid_closeTerm pe h

/-- Equal closed classes give validity at every free context, hidden slots
included. A model admitted at `Γ` is coherent for every name type
(`typingCoherent_empty_of_named`), so it is admitted for the closed judgment. -/
theorem valid_of_closeTerm_eq
    (h : CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b)) :
    Valid pe a b := by
  intro da db V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
  exact (denote_eq_iff_closed J M da db).mpr (CategoricalEquations.sound pe h
    (closeDerivation da) (closeDerivation db) J M (typingCoherent_empty_of_named J M coherent)
    shared pureInstr)

/-- At every free context, named validity is exactly equality of the closed
classes at the full closed context. -/
theorem valid_iff_closeTerm_eq :
    Valid pe a b ↔
      CategoricalEquations.ofTerm pe (closeTerm a) = CategoricalEquations.ofTerm pe (closeTerm b) :=
  ⟨fun h => CategoricalEquations.complete pe (valid_closeTerm pe h), valid_of_closeTerm_eq pe⟩

/-- With every slot visible, closing also reflects validity. -/
theorem valid_iff_valid_closeTerm (visible : AllSlotsVisible Γ) :
    Valid pe a b ↔ CategoricalEquations.Valid pe (closeTerm a) (closeTerm b) :=
  ⟨valid_closeTerm pe, fun h =>
    sound pe ((ofTerm_eq_iff_closeTerm pe visible).mpr (CategoricalEquations.complete pe h))⟩

end Validity

section Denotation

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

/-- A term and its closing have the same denotation, up to the canonical
change of environment. -/
theorem denote_closeTerm (a : Term Φ Γ β A e) (da : Derivation Φ Γ β a.val A) :
    denote J M da = J.map (closeEnvIso M Γ β).hom ≫ denote J M (closeDerivation da) :=
  denote_close J M da

end Denotation

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named
