module

public import Silmaril.Wasm.V1.SOS.FrameTrap.Thms

/-! # Structured native explicit-return entry

No raw-code parser: an Entry encodes one administrative frame with exactly the
listed operands followed by return, without a tail or outer evaluation context.
-/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameReturn
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

structure Entry (H : Type) where
  store : Store H
  outer : Frame
  inner : Frame
  arity : Nat
  operands : List Value

def Entry.source {H : Type} (e : Entry H) : Config H :=
  ⟨e.store, e.outer, [.frame e.arity e.inner (values e.operands ++ [.source .return_])]⟩
def Entry.residual {H : Type} (e : Entry H) : Config H :=
  ⟨e.store, e.outer, values e.operands⟩

/-- Excess operands are excluded, not claimed stuck. -/
def admitted {H : Type} (e : Entry H) : Prop := e.operands.length ≤ e.arity

/-- Independent native rule, no executable or Step premise. -/
inductive Rule {H : Type} (e : Entry H) : Config H → Prop where
  | returned (arity : e.operands.length = e.arity) : Rule e e.residual

inductive Outcome (H : Type) where
  | next (residual : Config H)
  | blocked
  | outside

def step {H : Type} (e : Entry H) : Outcome H :=
  if e.operands.length = e.arity then .next e.residual
  else if e.operands.length < e.arity then .blocked else .outside

inductive Stop where
  | returned | blocked | outside | fuelLimit
  deriving DecidableEq

/-- One reduction attempt, then one return observation; every stop retains a Config.
The return values are the residual code, not an unordered observation. -/
def run {H : Type} (fuel : Nat) (e : Entry H) : Config H × Stop :=
  match fuel with
  | 0 => (e.source, .fuelLimit)
  | n + 1 => match step e with
    | .next d => if n = 0 then (d, .fuelLimit) else (d, .returned)
    | .blocked => (e.source, .blocked)
    | .outside => (e.source, .outside)
end Silmaril.Wasm.V1.SOS.FrameReturn
