module

public import Silmaril.Calculi.ForspImplementations.Defs
public import Silmaril.Calculi.ForspMaps.Thms
public import Silmaril.Calculi.Forsp.Thms

/-! # Relating concrete execution to a model without categorical imports -/

@[expose] public section
namespace Silmaril.Calculi.Forsp

namespace Model.Hom

variable {A B C : Model}

def id (A : Model) : Hom A A :=
  ⟨Map.id, Map.respects_id _, Map.preserves_id _, Map.lifts_id _⟩

/-- Apply the left arrow first, as in diagrammatic composition. -/
def comp (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨g.map.comp f.map, g.respects.comp f.respects, g.preserves.comp f.preserves, g.lifts.comp f.lifts⟩

theorem ext {f g : Hom A B} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

variable (f : Hom A B) (n : Nat) (c : A.types.Config) (v : B.types.Result)

theorem runs_image :
    Runs B.rules B.spec n (f.map.config c) v ↔
      ∃ u, Runs A.rules A.spec n c u ∧ f.map.result u = v :=
  f.respects.runs_image f.preserves f.lifts

theorem within_image :
    Within B.rules B.spec n (f.map.config c) v ↔
      ∃ u, Within A.rules A.spec n c u ∧ f.map.result u = v :=
  f.respects.within_image f.preserves f.lifts

theorem stuck_iff : Stuck B.rules B.spec (f.map.config c) ↔ Stuck A.rules A.spec c :=
  f.respects.stuck_iff f.preserves f.lifts

theorem diverges_iff : Diverges B.rules B.spec (f.map.config c) ↔ Diverges A.rules A.spec c :=
  f.respects.diverges_iff f.preserves f.lifts

end Model.Hom

namespace LawfulImplementation

variable {S D P W : Type} [DecidableEq S]

/-- Run a portable handler using any lawful environment and stack types. -/
abbrev adapted (E K : Type) [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
    [LawfulEnv S (Obj S D P) E] [LawfulStack (Obj S D P) K]
    (r : Rules S W) (h : ListHandler S D P W) : LawfulImplementation where
  machine := ⟨⟨S, D, P, E, K, W⟩, r, adapt h⟩
  portable := h
  agrees := adapt_implements h

abbrev lists (r : Rules S W) (h : ListHandler S D P W) : LawfulImplementation :=
  adapted (Env S D P) (Stack S D P) r h

abbrev arrays (r : Rules S W) (h : ListHandler S D P W) : LawfulImplementation :=
  adapted (Array (S × Obj S D P)) (Array (Obj S D P)) r h

variable (I : LawfulImplementation)

/-- Input and output are the observable views of an actual concrete run. -/
theorem run_iff (n : Nat) (c : I.machine.types.Config) (u : I.model.types.Result) :
    Within I.model.rules I.model.spec n (c.view id) u ↔ (I.machine.run n c).view id = u :=
  run_view_iff I.agrees c

theorem execute_eq (n : Nat) (c : I.machine.lists.Config) :
    I.machine.execute n c = run I.machine.rules I.portable n c := by
  rw [Implementation.execute, Implementation.run, run_view I.agrees, Config.view_load]

theorem dispatch_eq (c : I.machine.types.Config) :
    dispatch I.model.rules (c.view id) =
      (I.machine.dispatch c).map (B := I.model.types) (fun u => u.view id) id id :=
  dispatch_view id I.model.rules rfl (fun _ => rfl) c

theorem execute_add (n m : Nat) (c : I.machine.lists.Config) :
    I.machine.execute (n + m) c = I.machine.advance m (I.machine.execute n c) := by
  rw [I.execute_eq, I.execute_eq, run_add]
  cases run I.machine.rules I.portable n c <;> simp [Implementation.advance, I.execute_eq]

@[simp] theorem advance_zero (u : I.machine.lists.Result) : I.machine.advance 0 u = u := by
  cases u <;> simp [Implementation.advance, I.execute_eq, run]

theorem advance_add (n m : Nat) (u : I.machine.lists.Result) :
    I.machine.advance (n + m) u = I.machine.advance m (I.machine.advance n u) := by
  cases u <;> first | rfl | exact I.execute_add n m _

/-- The observable interpretation of a concrete handler is unique. -/
theorem portable_unique (h : I.machine.lists.Handler) (ha : Implements I.machine.handler h) :
    h = I.portable := by
  funext p st
  have eq := (ha p st.load).symm.trans (I.agrees p st.load)
  simpa only [Store.view_load] using eq

variable {I} {J : LawfulImplementation}

def homOfMap (f : Map I.model.S I.model.D I.model.P I.model.W J.model.S J.model.D J.model.P J.model.W)
    (hr : f.Respects I.model.rules J.model.rules) (hh : f.Commutes I.portable J.portable) : Hom I J :=
  ⟨f, hr, hh.preserves, hh.lifts⟩

theorem commutes (f : Hom I J) : f.map.Commutes I.portable J.portable :=
  fun p st => f.preserves p st _ rfl

/-- This works for any related concrete inputs, without normalizing hidden state. -/
theorem run_map (f : Hom I J) (n : Nat) {x : I.machine.types.Config} {y : J.machine.types.Config}
    (he : y.view id = f.map.config (x.view id)) :
    (J.machine.run n y).view id = f.map.result ((I.machine.run n x).view id) :=
  f.respects.run_view (commutes f) I.agrees J.agrees n he

theorem execute_map (f : Hom I J) (n : Nat) (c : I.machine.lists.Config) :
    J.machine.execute n (f.map.config c) = f.map.result (I.machine.execute n c) := by
  rw [execute_eq, execute_eq]
  exact f.respects.run (commutes f) n c

theorem advance_map (f : Hom I J) (n : Nat) (u : I.machine.lists.Result) :
    J.machine.advance n (f.map.result u) = f.map.result (I.machine.advance n u) := by
  cases u <;> first | rfl | exact execute_map f n _

end LawfulImplementation
end Silmaril.Calculi.Forsp
