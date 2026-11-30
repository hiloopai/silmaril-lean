module

import Mathlib.Data.Sigma.Basic
import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs
meta import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Defs
meta import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Defs
meta import Mathlib.Data.Sigma.Basic

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Regression

open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (i1)
open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF (TargetOp evalOp)
open Values (Facts)

private def i8 : Width := ⟨8, by decide⟩

private inductive Label : List Width → Type where
  | relay : Label [i8]
  | exit : Label [i8]
  deriving DecidableEq

private instance : DecidableEq (Target Label) := inferInstance

private def cfg : Cfg TargetOp Label [i1, i8, i8] [i8] where
  entry := .terminator (.condBr .here
    ⟨.relay, .cons (.there .here) .nil⟩
    ⟨.relay, .cons (.there (.there .here)) .nil⟩)
  block
    | .relay => .letOp (.original (.constant (w := i1) 1)) .nil
        (.terminator (.condBr .here
          ⟨.exit, .cons (.there .here) .nil⟩
          ⟨.exit, .cons (.there (.there (.there .here))) .nil⟩))
    | .exit => .terminator (.ret (.cons .here .nil))

private def relay : Target Label := ⟨[i8], .relay⟩
private def blocks : List (Target Label) := [relay, ⟨[i8], .exit⟩]

private def inputs (test : BitVec 1) : Env [i1, i8, i8] :=
  .cons test (.cons 23 (.cons 71 .nil))

private def seed : Facts [i1, i8, i8] := Values.ofEnv (inputs 0)
private def unknown : Facts [i1, i8, i8] := fun _ _ => .overdefined

private def slots (code : Cfg TargetOp Label [i1, i8, i8] [i8]) (source : BlockId Label) :
    Bool × Bool × Bool :=
  let layout := shape code source
  ((layout.target .jump).isSome, (layout.target .onTrue).isSome, (layout.target .onFalse).isSome)

private def valueAt (code : Cfg TargetOp Label [i1, i8, i8] [i8]) (fuel : Nat)
    (test : BitVec 1) : Option (BitVec 8) :=
  (code.run evalOp fuel (inputs test)).map fun env => env.get .here

private def specialized := pruneChecked cfg evalOp blocks seed
private def general := pruneChecked cfg evalOp blocks unknown

-- Both entry arms go to relay. The false arm passes 71, while the true arm passes 23.
-- The relay in turn keeps its true arm and forwards its block argument to exit.
example : specialized.map (fun out => out.cfg.entry) =
    some (.terminator (.br ⟨.relay, .cons (.there (.there .here)) .nil⟩)) := rfl

#guard specialized.map (fun out => slots out.cfg none) == some (true, false, false)
#guard specialized.map (fun out => slots out.cfg (some relay)) == some (true, false, false)
#guard specialized.any (fun out => decide (out.originalSlot none .jump = .onFalse))
#guard specialized.any (fun out => decide (out.originalSlot (some relay) .jump = .onTrue))
#guard specialized.map (fun out => valueAt out.cfg 3 0) == some (some 71)
#guard specialized.map (fun out => valueAt out.cfg 2 0) == some none

-- The general seed admits both parallel entry occurrences and both argument packets.
#guard (Solver.solveChecked cfg evalOp blocks unknown).any (fun state =>
  state.recorded none .onTrue && state.recorded none .onFalse)

example : general.map (fun out => out.cfg.entry) = some cfg.entry := rfl

#guard general.map (fun out => slots out.cfg none) == some (false, true, true)
#guard general.any (fun out =>
  decide (out.originalSlot none .onTrue = .onTrue ∧ out.originalSlot none .onFalse = .onFalse))
#guard general.map (fun out => (valueAt out.cfg 3 0, valueAt out.cfg 3 1)) == some (some 71, some 23)

-- An unseen guard records neither arm and preserves the original conditional.
example : (pruneChecked cfg evalOp blocks (fun _ _ => .bottom)).map (fun out => out.cfg.entry) =
    some cfg.entry := rfl

-- Relay's structural successor must be in the inventory even when considering a specialized seed.
#guard (pruneChecked cfg evalOp [relay] seed).isNone

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Prune.Regression
