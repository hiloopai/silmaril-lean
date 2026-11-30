module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Iteration.Chosen.Laws.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.BoundSimulation.InstructionFree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.RetainedLet.Defs

/-! # Least contextual closure under typed uniformity

State maps are specified on the guarded Paper singleton category. Each
commuting premise is tested in the relation being closed. The source
category supplies typed representatives and the operations in the rule. -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton.Uniformity

open CategoryTheory CategoryTheory.Limits

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

local notation "P" => Paper.TypeCategory (τ := τ) Φ

/-- A state map represented by returning a well-typed instruction-free term.
This permits projections, case and abort as well as constructor values. -/
def InstructionFreeReturn : MorphismProperty P :=
  fun A D f => ∃ (a : Tm Φ) (ha : Tm.HasType [show τ from A] a (show τ from D)),
    BoundSimulation.InstructionFree a ∧ f = Paper.TypeCategory.ofRegion (RetainedLet.returnOnce_typed ha)

/-- Read equality of typed singleton arrows using guarded representatives. -/
def OnArrows (R : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)
    {X Y : P} (f g : X ⟶ Y) : Prop :=
  ∀ {r s : Region Φ} (hr : ValueBranches [show τ from X] r [show τ from Y])
    (hs : ValueBranches [show τ from X] s [show τ from Y]),
    f = Paper.TypeCategory.ofRegion hr → g = Paper.TypeCategory.ofRegion hs →
      R [show τ from X] r s [show τ from Y]

/-- Relations that contain the given seeds and are closed under the
contextual rules and under typed uniformity for the specified state maps. -/
structure Closed (Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)
    (State : MorphismProperty P) (R : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop) : Prop where
  contextual : ∀ {Γ r s L},
    Extension.Eqv (fun Γ r s L => Seed Γ r s L ∨ R Γ r s L) Γ r s L → R Γ r s L
  uniformity : ∀ {A D B : P} (f : A ⟶ B ⨿ A) (g : D ⟶ B ⨿ D) {h : A ⟶ D},
    State h → OnArrows R (f ≫ coprod.map (𝟙 B) h) (h ≫ g) →
      OnArrows R (Paper.TypeCategory.iterate f) (h ≫ Paper.TypeCategory.iterate g)

/-- The intersection of native relations closed under the inference rules. -/
def Least (Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)
    (State : MorphismProperty P) (Γ : VCtx τ) (r s : Region Φ) (L : LCtx τ) : Prop :=
  ∀ (R : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop), Closed Seed State R → R Γ r s L

end Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton.Uniformity
