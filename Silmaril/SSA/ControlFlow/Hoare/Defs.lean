module

public import Silmaril.SSA.ControlFlow.Hoare.Observations
public import Silmaril.Logic.Hoare.Fragment.Kernel
import Silmaril.Proofs.SSA.ControlFlow.Hoare.Observations

/-! Feed the actual trace-bearing first exits and halts into the shared
fragment interpreter. Accessibility and progress determine its nonprogress
observation. No oracle for termination is claimed. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow.Window
open Silmaril.Logic.Hoare.Fragment
open Silmaril.Semantics.Region

universe u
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

/-- Only outputs classified as `.inl` feed the next fragment. Escapes
can carry typed jumps, halt reasons and traces. The entry injection
establishes membership in support before the first step. -/
def fragment {I : Type*} {F : I → Type u} {X : Type u} {i j : I}
    (w : Window S L E H (F j ⊕ X)) (enter : F i → w.Start) :
    (Kernel.program F X).Code i j :=
  ⟨fun a => w.behavior (enter a)⟩

/-- The live/exit distinction of an executable driver makes the
classification exhaustive on all actual first exits. -/
def ofDriver {A B K} (d : Driver A B L K) (classify : B → Y) :
    Window (A ⊕ B) (L ⊕ K) Empty Empty Y where
  system := d.system
  support := Driver.internal
  normal _ _ t := match t with
    | .inl _ => .trap
    | .inr b => .returned (classify b)
  halted k := nomatch k

end Silmaril.SSA.ControlFlow.Window
