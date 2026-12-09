module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite

/-- Independent of returned adequacy; only actual positive pending histories. -/
def DivergenceAdequate {k : Nat} (host : HostSemantics (Fin k)) (R : CoreReplies k)
    (D : Fin k → Store (Fin k) → Prop) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p s, History R hk schedule (i :: remaining) p s → (host i s [] .diverged ↔ D i s)
def ReachedD {k : Nat} (R : CoreReplies k) (D : Fin k → Store (Fin k) → Prop) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∃ i remaining p s, History R hk schedule (i :: remaining) p s ∧ D i s

/-- Eligibility at THIS actual control, not a D fact at another token/store. -/
def EligibleD {k : Nat} (R : CoreReplies k) (D : Fin k → Store (Fin k) → Prop) (hk : Bound k) (schedule : List (Fin k)) : Control k → Prop
  | .parked i remaining p s => History R hk schedule (i :: remaining) p s ∧ D i s
  | _ => False

/-- One rank for every k, including genuine startup and unbounded trap residue. -/
def stage {k : Nat} (schedule : List (Fin k)) : Control k → Nat
  | .entry => 2 * schedule.length + 4
  | .invocation => 2 * schedule.length + 3
  | .body remaining _ _ => 2 * remaining.length + 2
  | .parked _ remaining _ _ => 2 * remaining.length + 3
  | .trapped _ _ _ => 2
  | .frame _ _ => 1
  | .done _ _ => 0
def residue {k : Nat} : Control k → Nat
  | .trapped w tail _ => w.length + tail.length + 1
  | _ => 0

def updatingDHost {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) : HostSemantics (Fin k) :=
  fun i s args out => updatingHost reply i s args out ∨ (args = [] ∧ out = .diverged ∧ D i s.globals.length)
def atTwoOne {k : Nat} (i : Fin k) (n : Nat) : Prop := i.val = 2 ∧ n = 1
def atOneOne {k : Nat} (i : Fin k) (n : Nat) : Prop := i.val = 1 ∧ n = 1
def finalOnly {k : Nat} (schedule : List (Fin k)) (_ : Fin k) (n : Nat) : Prop := n = schedule.length
def postTrapOnly {k : Nat} (_ : Fin k) (n : Nat) : Prop := n = 3
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence
