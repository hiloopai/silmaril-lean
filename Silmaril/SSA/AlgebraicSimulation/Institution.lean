module

public import Silmaril.SSA.AlgebraicSimulation.Defs

/-! The signature category fixes the carriers. The institution uses
discrete categories of lawful assignments. -/

@[expose] public section
namespace Silmaril.SSA.AlgebraicSimulation
open CategoryTheory Silmaril.Logic.Institution

variable {S T U : Signature} {I W E O : Type}

instance : Category Signature where
  Hom := SigMap
  id := SigMap.identity
  comp := SigMap.then
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem CFG.map_id (g : CFG S I W O) : g.map (.identity S) = g := by
  simp [CFG.map, SigMap.identity, code_id]

theorem CFG.map_comp (g : CFG S I W O) (f : SigMap S T) (h : SigMap T U) :
    g.map (f.then h) = (g.map f).map h := by
  simp [CFG.map, SigMap.then, code_comp]

theorem Sentence.map_id (s : Sentence S I W O) : s.map (.identity S) = s := by
  simp [Sentence.map, CFG.map_id]

theorem Sentence.map_comp (s : Sentence S I W O) (f : SigMap S T) (h : SigMap T U) :
    s.map (f.then h) = (s.map f).map h := by
  simp [Sentence.map, CFG.map_comp]

/-- Execution commutes with renaming, including the world and the trace. -/
theorem CFG.machine_map (g : CFG S I W O) (f : SigMap S T) (M : Model T W E) :
    (g.map f).machine M = g.machine (reduct f M) := by
  simp [CFG.machine, CFG.map, reduct, code_eval]

/-- Satisfaction is invariant under a change of signature. -/
theorem satisfaction (f : SigMap S T) (M : Model T W E) (s : Sentence S I W O) :
    Holds M (s.map f) ↔ Holds (reduct f M) s := by
  unfold Holds Sentence.map
  rw [CFG.machine_map, CFG.machine_map]
  rfl

variable (I W E O : Type)

def room (S : Signature) : Room :=
  ⟨Sentence S I W O, Cat.of (Discrete (Model S W E)), fun M s => Holds M.as s⟩

def corridor (f : SigMap S T) : room I W E O S ⟶ room I W E O T :=
  ⟨Sentence.map f, Discrete.functor (fun M => Discrete.mk (reduct f M)),
    fun M s => satisfaction f M.as s⟩

def toRooms : Signature ⥤ Room where
  obj := room I W E O
  map := corridor I W E O
  map_id _ := Corridor.ext (funext Sentence.map_id) (Discrete.functor_ext fun _ => rfl)
  map_comp f h := Corridor.ext (funext fun s => Sentence.map_comp s f h)
    (Discrete.functor_ext fun _ => rfl)

/-- Inputs, worlds, events and projected exit types are fixed across
signature changes. Both private CFG interfaces travel with the sentence. -/
def institution : ClassicInstitution Signature :=
  ClassicInstitution.ofRoomFunctor (toRooms I W E O)

end Silmaril.SSA.AlgebraicSimulation
