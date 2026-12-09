module

public import Silmaril.Wasm.V1.SOS.EmptyFrame.Thms

/-! # Opt-in native frame-trap boundary

Adds trapped administrative frames and terminal traps to the empty-frame
profile without changing that profile's observations or runtime code.
-/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FrameTrap
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

inductive Rule {H : Type} : Config H → Config H → Prop where
  | base {c d : Config H} (h : EmptyFrame.Rule c d) : Rule c d
  | trap (s : Store H) (outer inner : Frame) (n : Nat) :
      Rule ⟨s, outer, [.frame n inner [.trap]]⟩ ⟨s, outer, [.trap]⟩

def admitted {H : Type} (c : Config H) : Bool :=
  match c.code with
  | [.trap] | [.frame _ _ [.trap]] => true
  | _ => EmptyFrame.admitted c

inductive Outcome (H : Type) where
  | next (residual : Config H)
  | returned | trapped | blocked | outside

def step {H : Type} (c : Config H) : Outcome H :=
  match c.code with
  | [.trap] => .trapped
  | [.frame _ _ [.trap]] => .next ⟨c.store, c.frame, [.trap]⟩
  | _ => match EmptyFrame.step c with
    | .next d => .next d
    | .returned => .returned
    | .blocked => .blocked
    | .outside => .outside

inductive Stop where
  | returned | trapped | blocked | outside | fuelLimit
  deriving DecidableEq

def run {H : Type} : Nat → Config H → Config H × Stop
  | 0, c => (c, .fuelLimit)
  | n + 1, c => match step c with
    | .next d => run n d
    | .returned => (c, .returned)
    | .trapped => (c, .trapped)
    | .blocked => (c, .blocked)
    | .outside => (c, .outside)
end Silmaril.Wasm.V1.SOS.FrameTrap
