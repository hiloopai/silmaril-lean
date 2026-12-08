module

public import Silmaril.Wasm.V1.Execution.Inversion

/-!
# Opt-in empty-frame completion slice

Independent native V1 rule and executable admission for completion of an empty
administrative frame. No host is invoked; stores and the outer frame are retained
exactly. An empty frame with nonzero result arity is blocked, not trapped. This
is a first W1 slice, not a V1 stepper or a W2 reflection claim.
-/

@[expose] public section

namespace Silmaril.Wasm.V1.SOS.EmptyFrame

open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

/-- Independent zero-premise machine rule: discard a completed void frame. -/
inductive Rule {H : Type} : Config H → Config H → Prop where
  | done (s : Store H) (outer inner : Frame) :
      Rule ⟨s, outer, [.frame 0 inner []]⟩ ⟨s, outer, []⟩

/-- Precisely the source domain on which native completeness is asserted. -/
def admitted {H : Type} (c : Config H) : Bool :=
  match c.code with
  | [] => true
  | [.frame _ _ []] => true
  | _ => false

inductive Outcome (H : Type) where
  | next (residual : Config H)
  | returned
  | blocked
  | outside

/-- Does not call an adapter, a host, or the relational semantics. -/
def step {H : Type} (c : Config H) : Outcome H :=
  match c.code with
  | [] => .returned
  | [.frame 0 _ []] => .next ⟨c.store, c.frame, []⟩
  | [.frame (_ + 1) _ []] => .blocked
  | _ => .outside

/-- Bounded driver observations retain the exact residual configuration. -/
inductive Stop where
  | returned | blocked | outside | fuelLimit
  deriving DecidableEq

/-- Fuel is a bound on attempts, never a divergence observation. -/
def run {H : Type} : Nat → Config H → Config H × Stop
  | 0, c => (c, .fuelLimit)
  | n + 1, c => match step c with
    | .next d => run n d
    | .returned => (c, .returned)
    | .blocked => (c, .blocked)
    | .outside => (c, .outside)

end Silmaril.Wasm.V1.SOS.EmptyFrame
