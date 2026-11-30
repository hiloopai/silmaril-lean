module

import Silmaril.SSA.Isotope.LetParIter.Refinement.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Isotope.LetParIter.Refinement

open CategoryTheory CategoryTheory.Limits
open Categorical (Laws denote)
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)

private abbrev word : Ty Unit := .base ()
private abbrev words := product word word

private inductive Instr where
  | prefix
  | seed (branch : Bool)
  | step (branch : Bool)
  | suffix

private instance : HasTy Instr (Ty Unit) where
  src
    | .prefix => unit
    | .seed _ => word
    | .step _ | .suffix => words
  trg _ := word

private abbrev Γ : Ctx Empty (Ty Unit) := .nil
private abbrev β : BoundCtx (Ty Unit) 1 := .snoc .nil word
private abbrev D {n : Nat} (δ : BoundCtx (Ty Unit) n) (t : Tm Empty Instr n) (A : Ty Unit) :=
  Parallel.Derivation Instr Γ δ t A

private def first (branch : Bool) : D β (.op (.seed branch) (.bv 0)) word :=
  .op (.bv (i := 0))

private def second (branch : Bool) :
    D (.snoc β word) (.op (.step branch) (.pair (.bv 1) (.bv 0))) word :=
  .op (.pair (.bv (i := 1)) (.bv (i := 0)))

-- The two staged bodies read the retained slot 2 and their own results in slots 1 and 0.
private def staged : D β
    (.let₂ (.par (.op (.seed false) (.bv 0)) (.op (.seed true) (.bv 0)))
      (.par (.op (.step false) (.pair (.bv 2) (.bv 1)))
        (.op (.step true) (.pair (.bv 2) (.bv 0))))) words :=
  .let₂ (.par (first false) (first true))
    (.par (Typing.leftResult (second false)) (Typing.underBinder (second true)))

private def independent : D β
    (.par (.let₁ (.op (.seed false) (.bv 0)) (.op (.step false) (.pair (.bv 1) (.bv 0))))
      (.let₁ (.op (.seed true) (.bv 0)) (.op (.step true) (.pair (.bv 1) (.bv 0))))) words :=
  .par (.let₁ (first false) (second false)) (.let₁ (first true) (second true))

-- Bind an instruction result before the hole, consume the hole's tuple afterwards,
-- and run that let chain in parallel with a sibling that can read the prefix result.
private def inContext {t : Tm Empty Instr 1} (d : D β t words) :
    D .nil (.let₁ (.op .prefix .unit)
      (.par (.let₁ t (.op .suffix (.bv 0))) (.op (.seed true) (.bv 0)))) words :=
  .let₁ (.op .unit) (.par (.let₁ d (.op (.bv (i := 0)))) (first true))

universe v₁ v₂ u₁ u₂

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] [∀ X Y : C, Preorder (X ⟶ Y)]
  (J : V ⥤ C) [StrongElgotFreydCategory J] (P : FreydCategory.OrderedParallel J)
  (M : TypeModel (Ty Unit) V) [InstructionModel J M Instr]
  (L : Laws J P)
  (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z},
    f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')

include L comp_mono in
private theorem contextual :
    denote J P M (inContext staged) ≤ denote J P M (inContext independent) := by
  apply let₁_mono J P M comp_mono le_rfl
  apply par_mono J P M comp_mono _ le_rfl
  apply let₁_mono J P M comp_mono _ le_rfl
  exact staged_le_independent J P M L comp_mono
    (first false) (first true) (second false) (second true)

-- An upward-closed observation of the closed staged program transfers to the independent one.
include L comp_mono in
example (observe : (J.obj (envObj M Γ .nil) ⟶ J.obj (M.obj words)) → Prop)
    (monotone : Monotone observe) (seen : observe (denote J P M (inContext staged))) :
    observe (denote J P M (inContext independent)) :=
  monotone (contextual J P M L comp_mono) seen

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``staged_le_independent, ``let₁_mono, ``par_mono, ``contextual] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"

end Silmaril.Isotope.LetParIter.Refinement
