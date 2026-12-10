module

public import Silmaril.Calculi.ForspImplementations.Thms
public import Silmaril.Calculi.ForspImplementations.Elgot.Thms
public import Mathlib.CategoryTheory.Category.KleisliCat

/-! # Kleisli natural transformations on the category of implementations -/

@[expose] public section
namespace Silmaril.Calculi.Forsp

open CategoryTheory Elgot

universe u

namespace Model

def expressionInputs : Model ⥤ Type where
  obj A := A.types.Value × A.types.Store
  map f := ↾(Prod.map f.map.obj f.map.store)
  map_id A := by ext x : 3; exact Prod.ext (Map.id_obj _) (Map.id_store _)
  map_comp f g := by
    ext x : 3
    exact Prod.ext (Map.comp_obj f.map g.map _).symm (Map.comp_store f.map g.map _).symm

/-- The possible return types of unbounded configuration denotations. -/
def terminals : Model ⥤ Type where
  obj A := A.types.Outcome
  map f := ↾(f.map.outcome)
  map_id A := by
    ext o : 3
    change Map.id.outcome o = o
    cases o <;> simp [Map.outcome]
  map_comp f g := by
    ext o : 3
    change (g.map.comp f.map).outcome o = g.map.outcome (f.map.outcome o)
    cases o <;> simp [Map.outcome]

def valueObservations : Model ⥤ Type where
  obj A := A.types.ValueObservation
  map f := ↾(f.map.valueObservation)
  map_id A := by
    ext v : 3
    change Map.id.valueObservation v = v
    obtain ⟨x, st⟩ := v; cases x <;> simp [Map.valueObservation, Except.map, Except.mapError]
  map_comp f g := by
    ext v : 3
    change (g.map.comp f.map).valueObservation v = g.map.valueObservation (f.map.valueObservation v)
    obtain ⟨x, st⟩ := v; cases x <;> simp [Map.valueObservation, Except.map, Except.mapError]

end Model

namespace LawfulImplementation

variable (m : Type → Type u) [Monad m] [LawfulMonad m]

/-- View changes are pure Kleisli arrows. Effects belong to the denotation. -/
def pureMaps : Type ⥤ KleisliCat m where
  obj := KleisliCat.mk m
  map f x := pure (f x)
  map_id _ := rfl
  map_comp f g := funext fun x => (pure_bind (m := m) (f x) (fun y => pure (g y))).symm

variable [Iterate m] [LawfulElgotMonad m]

def configSemantics :
    interpretation ⋙ Model.configurations ⋙ pureMaps m ⟶
      interpretation ⋙ Model.terminals ⋙ pureMaps m where
  app I := (I.portableElgot m).config
  naturality I J f := by
    funext c
    exact (pure_bind _ _).trans ((f.respects.elgot_config (elgot_commutes f) c).trans
      (bind_pure_comp _ _).symm)

def valueSemantics :
    interpretation ⋙ Model.expressionInputs ⋙ pureMaps m ⟶
      interpretation ⋙ Model.valueObservations ⋙ pureMaps m where
  app I x := (I.portableElgot m).eval x.1 x.2
  naturality I J f := by
    funext x
    exact (pure_bind _ _).trans ((f.respects.elgot_expression (elgot_commutes f) x.1 x.2).trans
      (bind_pure_comp _ _).symm)

/-- The components can be evaluated on any concrete representative. -/
theorem configSemantics_view (I : LawfulImplementation) (c : I.machine.types.Config) :
    (configSemantics m).app I (c.view id) =
      I.machine.types.viewOutcome <$> (I.machine.elgot m).config c :=
  (I.projects (m := m)).config c

theorem valueSemantics_view (I : LawfulImplementation) (b : I.machine.types.Value)
    (st : I.machine.types.Store) :
    (valueSemantics m).app I (b, st.view id) =
      I.machine.types.viewValue <$> ((I.machine.elgot m).expression b).run.run st :=
  (I.projects (m := m)).expression b st

end LawfulImplementation
end Silmaril.Calculi.Forsp
