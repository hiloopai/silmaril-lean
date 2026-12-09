module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Soundness.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Equations

/-! # Direct LetCase soundness in distributive Freyd models, without iteration

Everything uses the direct LetCase denotation for a
`DistributiveFreydCategory J`. No `Iteration` or `ElgotCategory` instance is
assumed, and the LetIter embedding is not a premise.

All 15 core laws hold:
- the structural laws `letBeta` (`denote_let_beta`), `letEta`, `unitEta`,
  `pairBeta` (`denote_pair_beta`), `pairEta` (`denote_pair_eta`), `caseBetaL`,
  `caseBetaR`, `caseEta`, `emptyInitial`;
- the sequencing laws `bindOp`, `bindLet`, `bindLetPair`, `bindLetCase`,
  `bindPair`, `bindCase`.

`denote_core` collects them.

Model assumptions of the main theorems:
- `TypingCoherent J M ν Φ`: the denotation does not depend on the chosen typing
  derivation.
- Shared tensor comparisons: `tensorIso R S = eqToIso e` for all `R` and `S`.
  This makes the transported diagonals central, which the sequencing laws and
  `pairBeta` use.
- A central unit (`FreydCategory.CentralUnit J`), used by the η laws and abort
  sequencing.
- Pure primitives (`IsPure pe f`) are interpreted by value maps. `letBeta` uses
  this.

The main theorems:
- `denote_equiv`: exact LetCase `Equiv` is sound.
- `denote_abortEquiv`: repaired LetCase `AbortEquiv` is sound.
- `denote_le_of_refinement`: LetCase `Refinement` over primitive refinements
  `R` and abort sequencing holds in every ordered model satisfying
  `Ordered.FreydLaws` (monotone composition, left whiskering and copairing)
  in which `R` holds.

Not claimed: completeness.
-/

public section

universe u v w u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LetCase.Semantics.Categorical

open CategoryTheory CategoryTheory.Limits PremonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (duplicate)

variable {τ : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
  {Φ : Type v} [HasTy Φ τ] {Γ : Ctx ν τ}
  {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "Env" => envObj M Γ
local notation "tensorIso" => Functor.StrongPremonoidal.tensorIso (J := J)

theorem denote_pair_beta {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {c : Tm ν Φ (n + 2)} {A B D : τ}
    (central : IsCentral (J.map (duplicate (Env β)) ≫ (tensorIso (Env β) (Env β)).inv))
    (centralExtended : IsCentral
      (J.map (duplicate (Env β ⊗ M.obj A)) ≫
        (tensorIso (Env β ⊗ M.obj A) (Env β ⊗ M.obj A)).inv))
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b B)
    (dc : Derivation Φ Γ (.snoc (.snoc β A) B) c D) :
    denote J M (.let₂ (.pair da db) dc) =
      denote J M (.let₁ da (.let₁ (db.lift (B := A)) dc)) :=
  EquationProofs.denote_pair_beta J M central centralExtended da db dc

theorem denote_bind_op {n : Nat} {β : BoundCtx τ n} {f : Φ}
    {a : Tm ν Φ n} {c : Tm ν Φ (n + 1)} {B : τ}
    (da : Derivation Φ Γ β a (instrSrc f))
    (dc : Derivation Φ Γ (.snoc β (instrTrg f)) c B) :
    denote J M (.let₁ (.op (f := f) da) dc) =
      denote J M (.let₁ da (.let₁ (.op (f := f) (.bv (ι := 0)))
        (dc.underBinder (X := instrSrc f)))) :=
  EquationProofs.denote_bind_op J M da dc

theorem denote_bind_let {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b c : Tm ν Φ (n + 1)} {A B D : τ}
    (central : IsCentral (J.map (duplicate (Env β)) ≫ (tensorIso (Env β) (Env β)).inv))
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ (.snoc β A) b B)
    (dc : Derivation Φ Γ (.snoc β B) c D) :
    denote J M (.let₁ (.let₁ da db) dc) =
      denote J M (.let₁ da (.let₁ db (dc.underBinder (X := A)))) :=
  EquationProofs.denote_bind_let J M central da db dc

theorem denote_bind_let_pair {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b : Tm ν Φ (n + 2)} {c : Tm ν Φ (n + 1)} {A B D F : τ}
    (central : IsCentral (J.map (duplicate (Env β)) ≫ (tensorIso (Env β) (Env β)).inv))
    (da : Derivation Φ Γ β a (product A B))
    (db : Derivation Φ Γ (.snoc (.snoc β A) B) b D)
    (dc : Derivation Φ Γ (.snoc β D) c F) :
    denote J M (.let₁ (.let₂ da db) dc) =
      denote J M (.let₂ da (.let₁ db ((dc.underBinder (X := A)).underBinder (X := B)))) :=
  EquationProofs.denote_bind_let_pair J M central da db dc

theorem denote_bind_pair {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {c : Tm ν Φ (n + 2)} {A B D : τ}
    (da : Derivation Φ Γ β a (product A B))
    (dc : Derivation Φ Γ (.snoc (.snoc β A) B) c D) :
    denote J M (.let₂ da dc) =
      denote J M (.let₁ da (.let₂ (.bv (ι := 0))
        (dc.rename (BoundCtx.Renaming.underTwoBinders β (product A B) A B)))) :=
  EquationProofs.denote_bind_pair J M da dc

theorem denote_bind_case {n : Nat} {β : BoundCtx τ n}
    {e : Tm ν Φ n} {l r : Tm ν Φ (n + 1)} {A B D : τ}
    (de : Derivation Φ Γ β e (coprod A B))
    (dl : Derivation Φ Γ (.snoc β A) l D) (dr : Derivation Φ Γ (.snoc β B) r D) :
    denote J M (.case de dl dr) =
      denote J M (.let₁ de (.case (.bv (ι := 0))
        (dl.underBinder (X := coprod A B)) (dr.underBinder (X := coprod A B)))) :=
  EquationProofs.denote_bind_case J M de dl dr

variable [FreydCategory.CentralUnit J] {ε : Type*} [HasEff Φ ε] {pe : ε}

/-- Every LetCase core law holds directly. -/
theorem denote_core (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (hax : CoreAxiom pe a b) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  EquationProofs.denote_core J M coherent shared pureInstr hax da db

/-- **Exact LetCase equivalence is sound**, without iteration. -/
theorem denote_equiv (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Equiv pe Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  EquationProofs.denote_equiv J M coherent shared pureInstr h da db

/-- **Repaired LetCase equivalence is sound**, without iteration. -/
theorem denote_abortEquiv (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortEquiv pe Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  EquationProofs.denote_abortEquiv J M coherent shared pureInstr h da db

/-- **Repaired LetCase refinement is sound** in lawful ordered distributive
Freyd models, without iteration. -/
theorem denote_le_of_refinement [∀ X Y : C, Preorder (X ⟶ Y)] (L : Ordered.FreydLaws C)
    (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {R : TypedRelation ν Φ τ}
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Refinement pe Γ (fun γ x y B => R γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da ≤ denote J M db :=
  EquationProofs.denote_le_of_refinement J M L coherent shared pureInstr hR h da db

end Silmaril.Isotope.LetCase.Semantics.Categorical
