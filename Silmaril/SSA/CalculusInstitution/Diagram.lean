module

public import Silmaril.SSA.CalculusInstitution.Thms
public import Silmaril.SSA.CalculusInstitution.EquationAction
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Categorical and monadic diagram equations

Signatures are categories. Models interpret composition and identity functorially,
and model morphisms are natural transformations. This also applies to free categories.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Diagram

open CategoryTheory Opposite Silmaril.Logic.Institution

universe v u w n

/-- A judgment fixes both endpoints. Terms are parallel arrows. -/
abbrev arrows : Language Cat.{v, u} where
  Judgment S := S × S
  Term a := a.1 ⟶ a.2

variable (C : Type n) [Category.{w} C]

/-- Change of signature precomposes diagrams and whiskers their transformations. -/
def diagrams : Cat.{v, u}ᵒᵖ ⥤ Cat where
  obj S := Cat.of (S.unop ⥤ C)
  map f := ((Functor.whiskeringLeft _ _ C).obj f.unop.toFunctor).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

def categorical : Semantics arrows.{v, u} where
  models := diagrams C
  Den M a := M.obj a.1 ⟶ M.obj a.2
  eval M _ f := M.map f

/-- Inline a signature map by applying the functor to both endpoints and arrows. -/
def inline {S : Cat.{v, u}} (p : Sentence arrows S) : Equation arrows S :=
  let F := p.link.toFunctor
  ⟨(F.obj p.equation.judgment.1, F.obj p.equation.judgment.2),
    F.map p.equation.lhs, F.map p.equation.rhs⟩

theorem sat_inline {S : Cat.{v, u}} (M : S ⥤ C) (p : Sentence arrows S) :
    ((categorical C).room S).Sat M p ↔ (categorical C).Holds M (inline p) := Iff.rfl

/-- Direct image of parallel arrows is functorial before quotienting. -/
def action : Action arrows.{v, u} where
  map f e := inline ⟨_, f, e⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- A diagram institution whose sentences are pairs of arrows in the ambient category.
Take `C = Kleisli T` for monadic diagrams. -/
def inlined : ClassicInstitution Cat.{v, u} :=
  action.classic (categorical C) (fun _ p M => sat_inline C M p)

/-- The identity diagram separates distinct inlined arrows. -/
theorem valid_self_iff {S : Cat.{v, u}} (p : Sentence arrows S) :
    (∀ M : S ⥤ S, ((categorical S).room S).Sat M p) ↔
      (inline p).lhs = (inline p).rhs :=
  ⟨fun h => h (𝟭 S), fun h M => congrArg M.map h⟩

/-- Diagram morphisms epic at the source preserve truth. -/
theorem preserves {S : Cat.{v, u}} {M N : S ⥤ C} (α : M ⟶ N) (p : Sentence arrows S)
    [Epi (α.app (inline p).judgment.1)] (h : ((categorical C).room S).Sat M p) :
    ((categorical C).room S).Sat N p := by
  change M.map (inline p).lhs = M.map (inline p).rhs at h
  change N.map (inline p).lhs = N.map (inline p).rhs
  rw [← cancel_epi (α.app (inline p).judgment.1), ← α.naturality, ← α.naturality, h]

/-- Diagram morphisms monic at the target reflect truth. -/
theorem reflects {S : Cat.{v, u}} {M N : S ⥤ C} (α : M ⟶ N) (p : Sentence arrows S)
    [Mono (α.app (inline p).judgment.2)] (h : ((categorical C).room S).Sat N p) :
    ((categorical C).room S).Sat M p := by
  change N.map (inline p).lhs = N.map (inline p).rhs at h
  change M.map (inline p).lhs = M.map (inline p).rhs
  rw [← cancel_mono (α.app (inline p).judgment.2), α.naturality, α.naturality, h]

variable {C} {D : Type n} [Category.{w} D]

/-- A faithful change of target preserves and reflects equality of arrows. -/
def changeTarget (F : C ⥤ D) [F.Faithful] :
    Inst.CoHom (categorical.{v, u} D).inst (categorical.{v, u} C).inst :=
  Semantics.comorphism _ _ (fun _ => id)
    { app := fun S => ((Functor.whiskeringRight S.unop C D).obj F).toCatHom
      naturality := fun _ _ _ => rfl }
    (fun _ _ _ => ⟨congrArg F.map, fun h => F.map_injective h⟩)

/-- Kleisli models interpret composition by monadic sequencing. -/
def monadic (T : CategoryTheory.Monad C) : Semantics arrows.{v, u} :=
  categorical (Kleisli T)

theorem recover (T : CategoryTheory.Monad C) {X Y : Kleisli T} (f : X ⟶ Y) :
    T.η.app X.of ≫ (Kleisli.Adjunction.fromKleisli T).map f = f.of := by
  change T.η.app X.of ≫ T.map f.of ≫ T.μ.app Y.of = f.of
  rw [← T.η.naturality_assoc, T.left_unit]
  exact Category.comp_id _

theorem faithful (T : CategoryTheory.Monad C) : (Kleisli.Adjunction.fromKleisli T).Faithful :=
  ⟨fun {X _} {f g} h => Kleisli.hom_ext ((recover T f).symm.trans
    ((congrArg (T.η.app X.of ≫ ·) h).trans (recover T g)))⟩

/-- Interpret a monadic diagram in the base category by Kleisli extension,
without assuming the unit is monic. -/
def kleisliComorphism (T : CategoryTheory.Monad C) :
    Inst.CoHom (categorical.{v, u} C).inst (monadic.{v, u} T).inst :=
  letI := faithful T
  changeTarget (Kleisli.Adjunction.fromKleisli T)

end Silmaril.SSA.CalculusInstitution.Diagram
