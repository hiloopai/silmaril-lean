module

public import Silmaril.Calculi.ForspControl.RTL.Thms
public import Silmaril.SSA.LambdaRTL.StatefulSSA.Examples
meta import Silmaril.Calculi.ForspControl.RTL.Defs
meta import Silmaril.SSA.LambdaRTL.StatefulSSA.Examples

/-! # Store observations from the shared Forsp executor -/

@[expose] public section
namespace Silmaril.Calculi.ForspControl.RTL.Examples

open Silmaril.SSA.LambdaRTL
open StatefulSSA.Examples (model clobber countdown initial observe)

/-- Decode the exit, retain the actual register file and require the
sentinel below the result to be intact. -/
def execute (code : Code Nat (StatefulSSA.Instr Nat Unit)) (σ : Nat → Nat) (fuel : Nat := 8000) :
    Option (CFG.Cyclic.Transfer Nat Nat Nat) :=
  match Forsp.run rules (handler model) fuel
      (.start (.list (prelude ++ code)) primitives [.sym .quote] σ) with
  | .done ⟨_, [.data (.val packet), .sym .quote], τ⟩ =>
      match decode packet with
      | some (k, .atom a) => some (k, a, τ)
      | _ => none
  | _ => none

/-- The handler observes the overwritten register. The lexical reading
of the same region would return 42. -/
example : Returns (Forsp.graph (handler model)) (region id clobber) (fun _ => 42)
    (transfer 7 (.atom 0)) (upd (upd (fun _ => 42) 0 0) 2 0) :=
  region_sound model id (out := (7, 0, _)) rfl

#guard (execute (region id clobber) (fun _ => 42)).map observe = some (7, 0, 0, 42)

/-- A self-recursive handler increments register one on each re-entry. -/
def count : Loop.Region Nat Nat Unit :=
  .loop (.br 9 (.var 0)) 9 0
    (.case (.val (.var 0)) 2 (.br 7 (.var 1))
      2 (.let1 1 (.app () (.var 1)) (.br 9 (.var 2))))

#guard (execute (structured id count) (initial 3)).map observe = some (7, 3, 0, 3)
#guard (execute (graph id countdown) (initial 3)).map observe = some (7, 3, 0, 3)

-- Compare both compilations with successful native cyclic runs.
#guard (List.range 9).all fun n =>
  let expected := (CFG.Cyclic.runFuel model countdown (2 * n + 2) (initial n)).map observe
  decide (expected = some (7, n, 0, n) ∧
    (execute (structured id count) (initial n)).map observe = expected ∧
    (execute (graph id countdown) (initial n)).map observe = expected)

end Silmaril.Calculi.ForspControl.RTL.Examples
