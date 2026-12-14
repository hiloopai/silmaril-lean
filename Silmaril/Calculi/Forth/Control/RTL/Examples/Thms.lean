module

public import Silmaril.Calculi.Forth.Control.RTL.Thms
public import Silmaril.SSA.LambdaRTL.StatefulSSA.Examples

/-! # Mutable joins, back edges, shadowed labels and insufficient fuel -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.RTL.Examples

open Silmaril.SSA.LambdaRTL
open StatefulSSA.Examples (model clobber countdown initial observe)

/-- A successful result must leave the sentinel below the transfer. -/
def execute (fuel : Nat) (p : Program Nat (StatefulSSA.Instr Nat Unit)) (σ : Nat → Nat) :
    Option (CFG.Cyclic.Transfer Nat Nat Nat) :=
  match Effects.run rules (handler model) fuel (.start p [.flag true] σ) with
  | .inl (.ok ⟨[.jump k (.atom x), .flag true], τ⟩) => some (k, x, τ)
  | _ => none

/-- The join reads the overwritten zero. Register one still contains 42. -/
theorem mutable_join :
    (execute 128 (named id clobber) (fun _ => 42)).map observe = some (7, 0, 0, 42) := rfl

/-- The first matching block wins, even on the return edge. -/
theorem cycle :
    (execute 192 (graph id countdown) (initial 1)).map observe = some (7, 1, 0, 1) := rfl

theorem short_budget : execute 4 (graph id countdown) (initial 3) = none := rfl

end Silmaril.Calculi.Forth.Control.RTL.Examples
