module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.NamedValidity.Thms

/-! # Categorical equations for intrinsically typed LetIter in a named free context

The quotient is the existing abort-sequencing quotient at a free context `Γ`
over any name type. `closeTerm` moves the free slots of `Γ` behind the bound
context, giving a term of the empty-free-context API. `reopenTerm` sends those
slots back to chosen names. When the names address every slot it is an exact
inverse, and both maps preserve the repaired equations.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named

open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic
  (RepairedNamedLocallySmallValidity NamedContext.SlotNames NamedContext.prepend
    NamedContext.freeSlots NamedContext.closeTm NamedContext.reopenTm NamedContext.closeHasType
    NamedContext.closeTm_effect NamedContext.reopenTm_hasType NamedContext.reopenTm_effect_le
    NamedContext.reopenTm_closeTm NamedContext.closeTm_reopenTm NamedContext.closeTm_abortEquiv
    NamedContext.reopenTm_abortEquiv)

universe w

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {ν : Type w} [DecidableEq ν]
  (pe : ε) (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) (A : τ) (e : ε)

/-- The existing abort-sequencing setoid on terms in the free context `Γ`. -/
abbrev setoid : Setoid (Term Φ Γ β A e) :=
  Intrinsic.abortSetoid pe

/-- The existing abort-sequencing quotient at the same typed interface. -/
abbrev Class : Type w :=
  Intrinsic.AbortClass (Φ := Φ) (Γ := Γ) (β := β) (A := A) (e := e) pe

/-- The bound context of a closed term: the slots of `Γ` sit behind `β`. -/
abbrev closedCtx : BoundCtx τ (Γ.length + n) :=
  NamedContext.prepend (NamedContext.freeSlots Γ) β

variable {Γ β A e}

/-- Form the categorical equation class of an intrinsically typed term. -/
abbrev ofTerm (a : Term Φ Γ β A e) : Class (Φ := Φ) pe Γ β A e :=
  Intrinsic.abortClass pe a

/-- Equality in the coherent shared-tensor, central-unit, locally small strong
Elgot Freyd models that respect primitive purity, with typing coherence over
the name type, at every pair of typing derivations of the endpoints. -/
def Valid (a b : Term Φ Γ β A e) : Prop :=
  ∀ (da : Derivation Φ Γ β a.val A) (db : Derivation Φ Γ β b.val A),
    RepairedNamedLocallySmallValidity pe da db

/-- Move the free slots behind the bound context. Types and effect bounds are
unchanged. -/
def closeTerm (a : Term Φ Γ β A e) : Term Φ (Ctx.nil : Ctx Empty τ) (closedCtx Γ β) A e :=
  ⟨NamedContext.closeTm Γ a.val, NamedContext.closeHasType a.prop.1,
    (NamedContext.closeTm_effect a.val).trans_le a.prop.2⟩

/-- Send the absorbed slots back to chosen names that address them. -/
def reopenTerm {names : Fin Γ.length → ν} (slots : NamedContext.SlotNames Γ names)
    (t : Term Φ (Ctx.nil : Ctx Empty τ) (closedCtx Γ β) A e) : Term Φ Γ β A e :=
  ⟨NamedContext.reopenTm Γ names t.val, NamedContext.reopenTm_hasType slots t.prop.1,
    (NamedContext.reopenTm_effect_le names t.val).trans t.prop.2⟩

/-- Closing is a bijection of typed terms when names address every slot. -/
def termEquiv {names : Fin Γ.length → ν} (slots : NamedContext.SlotNames Γ names) :
    Term Φ Γ β A e ≃ Term Φ (Ctx.nil : Ctx Empty τ) (closedCtx Γ β) A e where
  toFun := closeTerm
  invFun := reopenTerm slots
  left_inv a := Subtype.ext (NamedContext.reopenTm_closeTm slots a.prop.1)
  right_inv t := Subtype.ext (NamedContext.closeTm_reopenTm slots t.val)

/-- Closing on classes, at every free context, including hidden slots. -/
def closeClass :
    Class (Φ := Φ) pe Γ β A e → CategoricalEquations.Class (Φ := Φ) pe (closedCtx Γ β) A e :=
  Quotient.map closeTerm fun a b h => NamedContext.closeTm_abortEquiv pe a.prop.1 b.prop.1 h

/-- Reopening on classes by names that address every slot. -/
def reopenClass {names : Fin Γ.length → ν} (slots : NamedContext.SlotNames Γ names) :
    CategoricalEquations.Class (Φ := Φ) pe (closedCtx Γ β) A e → Class (Φ := Φ) pe Γ β A e :=
  Quotient.map (reopenTerm slots) fun _ _ h => NamedContext.reopenTm_abortEquiv pe slots h

/-- The named quotient is the empty-free-context quotient at the closed bound
context, when names address every slot. -/
def classEquiv {names : Fin Γ.length → ν} (slots : NamedContext.SlotNames Γ names) :
    Class (Φ := Φ) pe Γ β A e ≃ CategoricalEquations.Class (Φ := Φ) pe (closedCtx Γ β) A e where
  toFun := closeClass pe
  invFun := reopenClass pe slots
  left_inv := Quotient.ind fun a => congrArg (Quotient.mk _) ((termEquiv slots).left_inv a)
  right_inv := Quotient.ind fun t => congrArg (Quotient.mk _) ((termEquiv slots).right_inv t)

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named
