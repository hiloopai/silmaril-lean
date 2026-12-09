module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Ordered.Thms
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseIter.Monadic
import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Soundness

/-! # Direct LetCase equations in distributive Freyd models, without iteration

Everything here uses the direct LetCase denotation for a
`DistributiveFreydCategory J`. No `Iteration` instance is assumed, and the
LetIter embedding is not a premise.

- `denote_equiv_of_core`: every `Equiv` congruence constructor (`refl`,
  `symm`, `trans`, `op`, `let₁`, `unit`, `pair`, `let₂`, `inl`, `inr`, `case`,
  `abort`) is sound, given typing coherence and soundness of the core axioms
  (`ax`).
- Core axioms proved directly:
  - `letEta`, `unitEta` and abort sequencing (`denote_let_abort`) for a central
    unit;
  - `caseBetaL`, `caseBetaR`;
  - `caseEta` for a central unit;
  - `emptyInitial`;
  - `bindLetCase`, already on main as `denote_bindLetCase`.
- The remaining core laws (`letBeta`, `pairBeta`, `pairEta`, `bindOp`,
  `bindLet`, `bindLetPair`, `bindPair`, `bindCase`) are proved in
  `LetCase.Semantics.Categorical.Equations`. Together with these they give
  unconditional `denote_equiv`, `denote_abortEquiv` and
  `denote_le_of_refinement`.
- `denote_abortSequence`: the abort-sequencing steps are sound.
- `denote_abortEquiv_of_equiv`: repaired `AbortEquiv` is sound whenever exact
  `Equiv` is (via the discrete order, which satisfies `FreydLaws`).
- `denote_le_of_abortRefinement`: refinement over `R` and abort sequencing is
  sound in lawful ordered models, given exact equational soundness and `R`.
- `Embedded.denote_derivation`: in a strong Elgot model the LetIter
  denotation of `Morphism.CaseIter.derivation d` equals the direct one.
  `Embedded.freydLaws_of_laws`: the LetIter `Ordered.Laws` restrict to
  `FreydLaws`. So the Elgot results of #7938 and these direct results are
  about the same arrows on the Elgot subclass.

Not claimed here: completeness.
-/

public section

universe v₁ v₂ u₁ u₂ u₃ u₄ u₅

namespace Silmaril.Isotope.LetCase.Semantics.Categorical

open CategoryTheory CategoryTheory.Limits CategoryTheory.PremonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel)

section Direct

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)
  {ν : Type u₄} [DecidableEq ν]
  {Φ : Type u₅} [HasTy Φ τ] [InstructionModel J M Φ]

local notation "U" => Functor.StrongPremonoidal.unitIso (J := J)

theorem denote_let_eta (h : IsCentral (U).hom)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (d : Derivation Φ Γ β t A) :
    denote J M (.let₁ d (.bv (ι := 0))) = denote J M d :=
  SoundnessProofs.denote_let_eta J M h d

theorem denote_unit_eta (h : IsCentral (U).hom)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n}
    (d : Derivation Φ Γ β t (unit : τ)) :
    denote J M (.let₁ d .unit) = denote J M d :=
  SoundnessProofs.denote_unit_eta J M h d

/-- Empty elimination can sequence its scrutinee explicitly. -/
theorem denote_let_abort (h : IsCentral (U).hom) {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ n} (d : Derivation Φ Γ β t (empty : τ)) (A : τ) :
    denote J M (.let₁ d (.abort (C := A) (.bv (ι := 0)))) = denote J M (.abort (C := A) d) :=
  SoundnessProofs.denote_let_abort J M h d A

theorem denote_case_beta_left {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {e : Tm ν Φ n} {l r : Tm ν Φ (n + 1)} {A B D : τ}
    (he : Derivation Φ Γ β e A) (hl : Derivation Φ Γ (.snoc β A) l D)
    (hr : Derivation Φ Γ (.snoc β B) r D) :
    denote J M (.case (.inl he) hl hr) = denote J M (.let₁ he hl) :=
  SoundnessProofs.denote_case_beta_left J M he hl hr

theorem denote_case_beta_right {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {e : Tm ν Φ n} {l r : Tm ν Φ (n + 1)} {A B D : τ}
    (he : Derivation Φ Γ β e B) (hl : Derivation Φ Γ (.snoc β A) l D)
    (hr : Derivation Φ Γ (.snoc β B) r D) :
    denote J M (.case (.inr he) hl hr) = denote J M (.let₁ he hr) :=
  SoundnessProofs.denote_case_beta_right J M he hl hr

theorem denote_case_eta [FreydCategory.CentralUnit J]
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {e : Tm ν Φ n} {A B : τ}
    (he : Derivation Φ Γ β e (coprod A B)) :
    denote J M (.case he (.inl (.bv (ι := 0))) (.inr (.bv (ι := 0)))) = denote J M he :=
  SoundnessProofs.denote_case_eta J M he

theorem denote_emptyInitial {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b c : Tm ν Φ (n + 1)} {A A' B : τ}
    (d : Derivation Φ Γ β a (empty : τ))
    (l : Derivation Φ Γ (.snoc β A) b B) (r : Derivation Φ Γ (.snoc β A') c B) :
    denote J M (.let₁ (.abort d) l) = denote J M (.let₁ (.abort d) r) :=
  SoundnessProofs.denote_emptyInitial J M d l r

variable {ε : Type*} [HasEff Φ ε] {pe : ε}

/-- Congruence closure: `Equiv` is sound when its core axioms are. -/
theorem denote_equiv_of_core (coherent : TypingCoherent J M ν Φ) {Γ : Ctx ν τ}
    (core : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ},
      CoreAxiom pe a b → ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A),
      denote J M da = denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Equiv pe Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  SoundnessProofs.denote_equiv_of_core J M coherent core h da db

theorem denote_abortSequence [FreydCategory.CentralUnit J] (coherent : TypingCoherent J M ν Φ)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortSequence Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  SoundnessProofs.denote_abortSequence J M coherent h da db

/-- Repaired LetCase equivalence is sound whenever exact equivalence is. -/
theorem denote_abortEquiv_of_equiv [FreydCategory.CentralUnit J] (coherent : TypingCoherent J M ν Φ)
    {Γ : Ctx ν τ}
    (hEq : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, Equiv pe Γ β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da = denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortEquiv pe Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  SoundnessProofs.denote_abortEquiv_of_equiv J M coherent hEq h da db

/-- Refinement over `R` and abort sequencing in lawful ordered distributive
Freyd models, given exact equational soundness and `R`. -/
theorem denote_le_of_abortRefinement [∀ X Y : C, Preorder (X ⟶ Y)] (L : Ordered.FreydLaws C)
    [FreydCategory.CentralUnit J] (coherent : TypingCoherent J M ν Φ) {Γ : Ctx ν τ}
    {R : TypedRelation ν Φ τ}
    (hEq : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, Equiv pe Γ β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da = denote J M db)
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Refinement pe Γ (fun γ x y B => R γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da ≤ denote J M db :=
  SoundnessProofs.denote_le_of_abortRefinement J M L coherent hEq hR h da db

end Direct

namespace Embedded

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)
  {ν : Type u₄} [DecidableEq ν]
  {Φ : Type u₅} [HasTy Φ τ] [InstructionModel J M Φ]

/-- In a strong Elgot model, the embedded LetIter denotation is the direct one. -/
theorem denote_derivation {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ n} {A : τ} (d : Derivation Φ Γ β t A) :
    LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation d) = denote J M d :=
  SoundnessProofs.Embedded.denote_derivation J M d

omit [SymmetricPremonoidalCategory C] [DistributivePremonoidalCategory C] [ElgotCategory C] in
/-- The LetIter order laws restrict to the LetCase ones. -/
theorem freydLaws_of_laws [∀ X Y : C, Preorder (X ⟶ Y)]
    (L : LetIter.Semantics.Categorical.Ordered.Laws C) : Ordered.FreydLaws C :=
  SoundnessProofs.Embedded.freydLaws_of_laws L

end Embedded

end Silmaril.Isotope.LetCase.Semantics.Categorical
