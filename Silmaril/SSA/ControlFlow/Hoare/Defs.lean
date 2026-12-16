module

public import Silmaril.SSA.ControlFlow.Hoare.Observations
public import Silmaril.Logic.Hoare.Fragment.Routing
import Silmaril.Proofs.SSA.ControlFlow.Hoare.Observations

/-! Feed the actual trace-bearing first exits and halts into the shared
fragment interpreter. Accessibility and progress determine its nonprogress
observation. No oracle for termination is claimed. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow.Window
open Silmaril.Logic.Hoare.Fragment
open Silmaril.Semantics.Region

variable {S L E H Y : Type*}

theorem observes_nonempty (w : Window S L E H Y) (s : w.Start) : ∃ z, w.observes s.val z :=
  Proofs.SSA.ControlFlow.Hoare.inhabited w s

/-- This is a nonempty set of possible observations, even if execution
never reaches a normal exit. -/
def behavior (w : Window S L E H Y) (s : w.Start) : Behavior Y :=
  ⟨{z | w.observes s.val z}, observes_nonempty w s⟩

/-- The existing trace-sensitive region liberal precondition. -/
def pre (w : Window S L E H Y) (q : Y → Prop) : S → Prop :=
  wp w.system w.support
    (fun l es t => Behavior.accepts False True q (some (w.normal l es t)))
    (fun k es t => Behavior.accepts False True q (some (w.halted k es t)))

end Silmaril.SSA.ControlFlow.Window
