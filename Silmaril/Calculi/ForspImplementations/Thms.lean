module

public import Silmaril.Calculi.ForspImplementations.Refinement
public import Mathlib.CategoryTheory.Types.Basic

/-!
# The categories of Forsp models and lawful implementations

Arrows transport observable states. Relational execution is natural
under direct image on sets of results. For lawful implementations
there is a single concrete result at each budget.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

open CategoryTheory

namespace Model

instance : Category Model where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] theorem hom_comp_map {A B C : Model} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).map = g.map.comp f.map := rfl

/-- Portable configurations include the whole lexical continuation. -/
def configurations : Model ⥤ Type where
  obj A := A.types.Config
  map f := ↾(f.map.config)
  map_id A := by ext c : 3; exact Map.id_config c
  map_comp f g := by ext c : 3; exact (Map.comp_config f.map g.map c).symm

def results : Model ⥤ Type where
  obj A := A.types.Result
  map f := ↾(f.map.result)
  map_id A := by ext u : 3; exact Map.id_result u
  map_comp f g := by ext u : 3; exact (Map.comp_result f.map g.map u).symm

/-- Primitive requests stay open. Only the index and remaining code change. -/
def dispatches : Model ⥤ Type where
  obj A := Dispatch A.types
  map f := ↾(fun d => d.map f.map.result f.map.prim f.map.obj)
  map_id A := by
    ext d : 3
    change d.map Map.id.result id (Map.id (W := A.W)).obj = d
    cases d <;> simp
  map_comp f g := by
    ext d : 3
    cases d <;> simp [Dispatch.map]; rfl

def openStep : configurations ⟶ dispatches where
  app A := ↾(dispatch A.rules)
  naturality _ _ f := by ext c : 3; exact f.respects.dispatch c

/-- Direct image permits non-injective maps of data, primitives and worlds. -/
def outcomes : Model ⥤ Type where
  obj A := Set A.types.Result
  map f := ↾(Set.image f.map.result)
  map_id A := by
    ext U : 3
    change Map.id.result '' U = U
    rw [show Map.id.result = id from funext Map.id_result, Set.image_id]
  map_comp f g := by
    ext U : 3
    change (g.map.comp f.map).result '' U = g.map.result '' (f.map.result '' U)
    rw [Set.image_image]; simp only [Map.comp_result]

/-- All outcomes at an exact transition count, including live prefixes. -/
def runs (n : Nat) : configurations ⟶ outcomes where
  app A := ↾(fun c => {u | Runs A.rules A.spec n c u})
  naturality _ _ f := by
    ext c : 3
    exact Set.ext (fun v => Hom.runs_image f n c v)

/-- With a budget, a final outcome may stop early. -/
def within (n : Nat) : configurations ⟶ outcomes where
  app A := ↾(fun c => {u | Within A.rules A.spec n c u})
  naturality _ _ f := by
    ext c : 3
    exact Set.ext (fun v => Hom.within_image f n c v)

end Model

namespace LawfulImplementation

instance : Category LawfulImplementation where
  Hom := Hom
  id I := Model.Hom.id I.model
  comp := Model.Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Interpret a lawful store implementation as a model of the core
operational semantics. Arrows act on its public list views. -/
def interpretation : LawfulImplementation ⥤ Model where
  obj := model
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The implementation hom-sets compare public views only. -/
def fullyFaithful : interpretation.FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : interpretation.Full := fullyFaithful.full
instance : interpretation.Faithful := fullyFaithful.faithful

/-- Replace each backend by its portable list realization. -/
def onLists : LawfulImplementation ⥤ LawfulImplementation where
  obj I := lists I.machine.rules I.portable
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Storage replacement is naturally isomorphic to identity in the
observable category. This makes no claim about hidden states. -/
def storageIso : 𝟭 LawfulImplementation ≅ onLists :=
  NatIso.ofComponents (fun I => fullyFaithful.preimageIso (Iso.refl I.model))
    (fun _ => rfl)

/-- Load, execute on the concrete store, and project the result.
The naturality square expresses representation-independent execution. -/
def execution (n : Nat) :
    interpretation ⋙ Model.configurations ⟶ interpretation ⋙ Model.results where
  app I := ↾(I.machine.execute n)
  naturality _ _ f := by ext c : 3; exact execute_map f n c

/-- Soundness and completeness at the interpreted graph. -/
theorem within_singleton (I : LawfulImplementation) (n : Nat) (c : I.machine.lists.Config) :
    (Model.within n).app I.model c =
      ({(execution n).app I c} : Set I.model.types.Result) := by
  apply Set.ext; intro u
  change Within I.machine.rules (graph I.portable) n c u ↔ u = I.machine.execute n c
  rw [Forsp.run_iff, execute_eq, eq_comm]

/-- The additive monoid of transition budgets acts on the result functor. -/
def evolution (n : Nat) :
    interpretation ⋙ Model.results ⟶ interpretation ⋙ Model.results where
  app I := ↾(I.machine.advance n)
  naturality _ _ f := by ext u : 3; exact advance_map f n u

@[simp] theorem evolution_zero : evolution 0 = 𝟙 (interpretation ⋙ Model.results) := by
  ext I u
  exact I.advance_zero u

theorem evolution_add (n m : Nat) : evolution (n + m) = evolution n ≫ evolution m := by
  ext I u
  exact I.advance_add n m u

theorem execution_add (n m : Nat) : execution (n + m) = execution n ≫ evolution m := by
  ext I c
  exact I.execute_add n m c

end LawfulImplementation
end Silmaril.Calculi.Forsp
