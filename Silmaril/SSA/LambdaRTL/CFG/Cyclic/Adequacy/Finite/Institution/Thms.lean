module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Institution.Defs

/-!
# The finite operational and least-solution normalization square

The horizontal maps compile and decompile realizations. The vertical
maps take the *same graph* from one semantics to the other. Adequacy
proves equality of their functions of model, input and external state.
-/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths

open CategoryTheory Silmaril.Elgot Silmaril.Logic.Institution
open Silmaril.Semantics.NondeterministicTrace

variable {M : Type → Type} {W F : Type}
  [Monoid W] [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
  (E : TraceView M W) (V K α : Type) [DecidableEq V] [DecidableEq K]

theorem rtl_eval (g : CFG V K F) :
    (operational E V K α).rtl g = (denotational E V K α).rtl g :=
  funext fun _ => funext fun _ => rtlAdequate E _ _ _ _

theorem ssa_eval (g : Comparison.LexicalGraph V K F) :
    (operational E V K α).ssa g = (denotational E V K α).ssa g :=
  funext fun _ => funext fun _ => ssaAdequate E _ _ _

def rtlEquiv :
    (operational E V K α).mutable.Image F ≃ (denotational E V K α).mutable.Image F :=
  Equiv.subtypeEquivRight fun b => exists_congr fun (g : CFG V K F) =>
    iff_of_eq (congrArg (· = b) (rtl_eval E V K α g))

def ssaEquiv :
    (operational E V K α).lexical.Image F ≃ (denotational E V K α).lexical.Image F :=
  Equiv.subtypeEquivRight fun b => exists_congr fun (g : Comparison.LexicalGraph V K F) =>
    iff_of_eq (congrArg (· = b) (ssa_eval E V K α g))

theorem rtlEquiv_of (g : CFG V K F) :
    rtlEquiv E V K α ((operational E V K α).mutable.of g) = (denotational E V K α).mutable.of g :=
  Subtype.ext (rtl_eval E V K α g)

theorem ssaEquiv_of (g : Comparison.LexicalGraph V K F) :
    ssaEquiv E V K α ((operational E V K α).lexical.of g) = (denotational E V K α).lexical.of g :=
  Subtype.ext (ssa_eval E V K α g)

variable (Q : E.Observations (K × α) → E.Observations (K × α) → Prop)

def rtlIso :
    ((operational E V K α).mutable.institution Q).I ≅ ((denotational E V K α).mutable.institution Q).I :=
  NatIso.ofComponents (fun _ => Reading.sameModels ((rtlEquiv E V K α).prodCongr (rtlEquiv E V K α))
    (fun _ _ => Iff.rfl)) fun {_ _} _ =>
      Room.hom_ext rfl (CategoryTheory.Functor.ext fun m => by cases m; rfl)

def ssaIso :
    ((operational E V K α).lexical.institution Q).I ≅ ((denotational E V K α).lexical.institution Q).I :=
  NatIso.ofComponents (fun _ => Reading.sameModels ((ssaEquiv E V K α).prodCongr (ssaEquiv E V K α))
    (fun _ _ => Iff.rfl)) fun {_ _} _ =>
      Room.hom_ext rfl (CategoryTheory.Functor.ext fun m => by cases m; rfl)

variable [Infinite V]

/-- Isomorphisms over the common category of primitive alphabets.
Tests may compare entire sets for equality or pointwise inclusion. -/
theorem square :
    (operational E V K α).normalizationIso Q ≪≫ ssaIso E V K α Q =
      rtlIso E V K α Q ≪≫ (denotational E V K α).normalizationIso Q := by
  apply Iso.ext
  exact NatTrans.ext (funext fun _ => Room.hom_ext rfl rfl)

/-- The native machine quotient also maps to the least-solution square. -/
theorem nativeSquare :
    Institution.comparisonIso V K M α ≪≫
        (denotational E V K α).ssaIso Eq Eq (denotational E V K α).matches_eq =
      (denotational E V K α).rtlIso Eq Eq (denotational E V K α).matches_eq ≪≫
        (denotational E V K α).normalizationIso Eq :=
  (denotational E V K α).square Eq Eq (denotational E V K α).matches_eq

/-- The powerset square compares exactly the sets of possible exits. -/
theorem powersetSquare :
    (operational TraceView.sets V K α).normalizationIso Eq ≪≫ ssaIso TraceView.sets V K α Eq =
      rtlIso TraceView.sets V K α Eq ≪≫ (denotational TraceView.sets V K α).normalizationIso Eq :=
  square TraceView.sets V K α Eq

/-- A missing partial result is the empty set on both sides. -/
theorem partSquare :
    (operational TraceView.part V K α).normalizationIso Eq ≪≫ ssaIso TraceView.part V K α Eq =
      rtlIso TraceView.part V K α Eq ≪≫ (denotational TraceView.part V K α).normalizationIso Eq :=
  square TraceView.part V K α Eq

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths
