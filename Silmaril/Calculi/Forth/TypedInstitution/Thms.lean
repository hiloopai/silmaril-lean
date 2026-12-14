module

public import Silmaril.Calculi.Forth.TypedInstitution.Defs

/-! # Change of signature and passage from finite to general typing -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Logic.Institution
open Typed (Shape)

universe u
variable {T : Type} {X Y Z : Signature T} {k : Fragment} {i o : Shape T}
variable {D : Type u} {sig : D → Signature T} (B : Observation k sig)

theorem translate_id (X : Signature T) : translate (k := k) (𝟙 X) = id := by
  funext ⟨i, o, s⟩
  cases s <;> simp only [translate, Observational.Sentence.map, Arrow.map_id, id_eq]

theorem translate_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    translate (k := k) (f ≫ g) = translate g ∘ translate f := by
  funext ⟨i, o, s⟩
  cases s <;> simp only [Function.comp_apply, translate, Observational.Sentence.map, Arrow.map_comp]

theorem Model.semantics_reduct (f : X ⟶ Y) (m : Model Y sig) {C : Type*} [Category* C]
    (F : Programs k (sig m.target) ⥤ C) :
    (m.reduct f).semantics F = rename k f ⋙ m.semantics F := by
  change rename k (f ≫ m.names) ⋙ F = rename k f ⋙ rename k m.names ⋙ F
  rw [rename_comp, Functor.assoc]

@[simp] theorem Model.behavior_concrete (d : D) (a : Arrow k (sig d) i o) :
    (concrete sig d).behavior B a = B.behavior d a :=
  congrArg (B.behavior d) a.map_id

theorem Model.behavior_reduct (f : X ⟶ Y) (m : Model Y sig) (a : Arrow k X i o) :
    (m.reduct f).behavior B a = m.behavior B (a.map f) :=
  congrArg (B.behavior m.target) (a.map_comp f m.names)

/-- This biconditional covers both equality and inclusion. -/
theorem Model.satisfaction (f : X ⟶ Y) (m : Model Y sig) (s : Sentence k X) :
    m.Sat B (translate f s) ↔ (m.reduct f).Sat B s := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> simp only [translate, Sat, Observational.Sentence.map, Observational.Sentence.Holds,
    behavior_reduct] <;> rfl

namespace Observation

def room (X : Signature T) : Room.{0, u, u} :=
  ⟨Sentence k X, Cat.of (Discrete (Model X sig)), fun m => m.as.Sat B⟩

def corridor (f : X ⟶ Y) : B.room X ⟶ B.room Y :=
  ⟨translate f, Discrete.functor (fun m => Discrete.mk (Model.reduct f m)),
    fun m s => Model.satisfaction B f m.as s⟩

def rooms : Signature T ⥤ Room.{0, u, u} where
  obj := B.room
  map f := B.corridor f
  map_id X := Corridor.ext (translate_id X) (Discrete.functor_ext fun _ => rfl)
  map_comp f g := Corridor.ext (translate_comp f g) (Discrete.functor_ext fun _ => rfl)

def institution : Inst.{1, 0, 0, u, u} where
  Sign := Signature T
  I := B.rooms

/-- Agreement of satisfaction gives identity corridors in both directions. -/
def comparison (H : Observation k sig)
    (agree : ∀ X (m : Model X sig) (s : Sentence k X), m.Sat B s ↔ m.Sat H s) :
    B.rooms ≅ H.rooms :=
  NatIso.ofComponents (fun X =>
    { hom := ⟨id, 𝟭 _, fun m s => (agree X m.as s).symm⟩
      inv := ⟨id, 𝟭 _, fun m s => agree X m.as s⟩ }) (fun {_ _} _ => rfl)

end Observation

variable (G : Observation .general sig)

theorem Sentence.include_translate (f : X ⟶ Y) (s : Sentence .finite X) :
    (translate f s).include = translate f s.include := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> rfl

theorem Model.include_sat (m : Model X sig) (s : Sentence .finite X) :
    m.Sat G s.include ↔ m.Sat G.finite s := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> rfl

def Observation.toGeneral : Inst.CoHom G.finite.institution G.institution where
  Φ := 𝟭 (Signature T)
  ρ :=
    { app _ := ⟨Sentence.include, 𝟭 _, fun m s => m.as.include_sat G s⟩
      naturality _ _ f := Corridor.ext (funext (Sentence.include_translate f)) rfl }

end Silmaril.Calculi.Forth.TypedInstitution
