module

public import Silmaril.Calculi.ForspImplementations.Thms
public import Silmaril.Calculi.ForspMaps.Examples

/-! # Changing storage and collapsing nondeterministic choices -/

@[expose] public section
namespace Silmaril.Calculi.Forsp.Implementation.Examples

open CategoryTheory

/-! ## Reindex a language and switch its storage -/

abbrev source := LawfulImplementation.lists Map.Examples.sourceRules Map.Examples.source
abbrev target := LawfulImplementation.arrays Map.Examples.targetRules Map.Examples.target

/-- Keep list storage and extend the alphabet and world. -/
def extend : source ⟶ LawfulImplementation.onLists.obj target :=
  LawfulImplementation.homOfMap Map.Examples.embed Map.Examples.respects Map.Examples.commutes

/-- Follow the extension with a change from list to array storage. -/
def compile : source ⟶ target := extend ≫ LawfulImplementation.storageIso.inv.app target

theorem compile_map : compile.map = Map.Examples.embed := rfl

theorem compile_correct (n : Nat) (c : Map.Examples.Source) :
    target.machine.execute n (Map.Examples.embed.config c) =
      Map.Examples.embed.result (source.machine.execute n c) :=
  LawfulImplementation.execute_map compile n c

/-- The initial ten transitions reach the inside of a call. Reload the
suspended result with its saved caller and spend six more transitions. -/
def resumed : ListResult (Option String) Int (Option Map.Examples.Binding) (Nat × Bool) :=
  target.machine.advance 6
    (target.machine.execute 10 (Map.Examples.embed.config Map.Examples.capture))

example : (match resumed with
    | .done st => some (st.stack, st.world)
    | _ => none) = some ([.data 17, .data 4], (42, false)) := by
  unfold resumed
  rw [← target.execute_add, target.execute_eq]
  rfl

/-! ## A branching primitive with a many-to-one change of data -/

/-- A primitive can choose any datum to force. For an empty alphabet
the request is stuck. -/
def choice (X : Type) : Model where
  S := Unit
  D := X
  P := Unit
  W := Unit
  rules := { quote := () }
  spec := fun _ st u => ∃ x, u = (.force (.data x), st)

/-- Surjectivity supplies a witness for every target choice. -/
def choices {X Y : Type} (g : X → Y) (onto : Function.Surjective g) :
    choice X ⟶ choice Y where
  map := ⟨id, g, id, id⟩
  respects := ⟨fun _ _ h => h, rfl, fun _ => rfl⟩
  preserves := by rintro _ _ _ ⟨x, rfl⟩; exact ⟨g x, rfl⟩
  lifts := by
    rintro _ st _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨(.force (.data x), st), ⟨x, rfl⟩, rfl⟩

def forgetBit : choice Bool ⟶ choice Unit := choices (fun _ => ()) (fun _ => ⟨false, rfl⟩)

def request (X : Type) : (choice X).types.Config :=
  ⟨.force (.prim ()) .nil, ⟨[], [], ()⟩, []⟩

def picked {X : Type} (x : X) : (choice X).types.Result :=
  .more ⟨.force (.data x) .nil, ⟨[], [], ()⟩, []⟩

theorem can_pick {X : Type} (x : X) :
    Step (choice X).rules (choice X).spec (request X) (picked x) :=
  .force ⟨x, rfl⟩

example : Stuck (choice Empty).rules (choice Empty).spec (request Empty) :=
  stuck_iff.mpr ⟨(), .nil, rfl, fun ⟨_, x, _⟩ => Empty.elim x⟩

example : picked true ≠ picked false := by intro h; cases h

example : forgetBit.map.result (picked true) = forgetBit.map.result (picked false) := rfl

/-- Despite the collision, the target has exactly the images of the
source results at every budget. -/
theorem forgetBit_correct (n : Nat) (u : (choice Unit).types.Result) :
    Within (choice Unit).rules (choice Unit).spec n (request Unit) u ↔
      ∃ v, Within (choice Bool).rules (choice Bool).spec n (request Bool) v ∧
        forgetBit.map.result v = u :=
  Model.Hom.within_image forgetBit n (request Bool) u

end Silmaril.Calculi.Forsp.Implementation.Examples
