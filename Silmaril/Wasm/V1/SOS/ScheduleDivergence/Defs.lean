module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleDivergence
open Silmaril.Wasm.Execution.Core CallSchedule
/-- Independent exact D outcomes, at the actual pending head and actual reached store only. -/
def DivergenceAdequate (host : HostSemantics Bool) (R : Replies)
    (D : Bool → Store Bool → Prop) (schedule : List Bool) : Prop :=
  ∀ b remaining p s, History R schedule (b :: remaining) p s → (host b s [] .diverged ↔ D b s)
def ReachedD (R : Replies) (D : Bool → Store Bool → Prop) (schedule : List Bool) : Prop :=
  ∃ b remaining p s, History R schedule (b :: remaining) p s ∧ D b s
/-- Remaining schedule length and administrative phase form the major rank. -/
def stage : Control → Nat
  | .body remaining _ _ => 2 * remaining.length + 2
  | .parked _ remaining _ _ => 2 * remaining.length + 3
  | .trapped _ _ _ => 2
  | .frame _ _ => 1
  | .done _ _ => 0
/-- Unbounded trap prefix/tail cleanup needs a separate lexicographic component. -/
def residue : Control → Nat
  | .trapped w tail _ => w.length + tail.length + 1
  | _ => 0
/-- Token/store-sensitive may-return AND independently may-diverge callback. -/
def updatingDHost (reply : Bool → Store Bool → NativeResult) (D : Bool → Store Bool → Prop) : HostSemantics Bool :=
  fun b s args out => match out with
  | .returned t r => args = [] ∧ t = bump b s ∧ r = (reply b s).toCore
  | .diverged => args = [] ∧ D b s
def rightAtOne (b : Bool) (s : Store Bool) : Prop := b = true ∧ s.globals.length = 1
def leftAtOne (b : Bool) (s : Store Bool) : Prop := b = false ∧ s.globals.length = 1
def finalOnly (_ : Bool) (s : Store Bool) : Prop := s.globals.length = 3
def postTrapOnly (_ : Bool) (s : Store Bool) : Prop := s.globals.length = 2
end Silmaril.Wasm.V1.SOS.ScheduleDivergence
