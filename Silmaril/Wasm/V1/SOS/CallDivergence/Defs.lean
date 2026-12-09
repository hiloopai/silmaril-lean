module
public import Silmaril.Wasm.V1.SOS.CallSequence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallDivergence
open Silmaril.Wasm.Execution.Core CallSequence

/-- Exact divergence outcomes only at sites reached through successful reply histories. -/
def DivergenceAdequate (host : HostSemantics Unit) (R : Replies) (D : Store Unit → Prop) (n : Nat) : Prop :=
  ∀ k p s, History R n (k + 1) p s → (host () s [] .diverged ↔ D s)

def ReachedD (R : Replies) (D : Store Unit → Prop) (n : Nat) : Prop :=
  ∃ k p s, History R n (k + 1) p s ∧ D s

/-- k counts ALL remaining calls in body, but only the TAIL calls in parked.
Thus body(k+1) -> parked(k) -> body(k) strictly decreases the major stage. -/
def stage : Control → Nat
  | .body k _ _ => 2 * k + 2
  | .parked k _ _ => 2 * k + 3
  | .trapped _ _ _ => 2
  | .frame _ _ => 1
  | .done _ _ => 0

/-- Arbitrary host prefixes and pending tails have no fixed uniform size bound. -/
def residue : Control → Nat
  | .trapped w tail _ => w.length + tail.length + 1
  | _ => 0

def updatingDHost (reply : Store Unit → NativeResult) (D : Store Unit → Prop) : HostSemantics Unit :=
  fun h s args out => updatingHost reply h s args out ∨ (args = [] ∧ out = .diverged ∧ D s)
end Silmaril.Wasm.V1.SOS.CallDivergence
