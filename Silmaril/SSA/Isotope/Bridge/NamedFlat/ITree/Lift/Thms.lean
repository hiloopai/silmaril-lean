module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Lift

/-! # Named RTL runs for primitives on a small carrier

The named RTL runner (`treeModel`) requires values one universe above the
events: events have type `Type u → Type u`, values have type `Type (u + 1)`.
A primitive `instr` whose values are in `Type u` is run at the carrier
`ULift α` through `liftPrim ULift.up ULift.down instr`. Its requests and
replies are the original events; only results are lifted.

For a table accepted by `elaborate` with no captures:
- `runSSA_lift'`: the lexical RTL run, with numbered exits, is the lift of
  the elaborated graph's `region` run under `instr`, at any environment.
- `run_lift'`: the same for the actual mutable RTL run (`CFG.Cyclic.run`) of
  a packet-closed table (`RoundTrip.PacketClosed`), by
  `run_packetClosed_obs`.
- `run_lower_inputs'`: the same with captures, when the initial store
  holds the lifted environment at every captured register.
- `run_lower'`: lowering the mutable RTL run gives exactly the elaborated
  region run, so RTL runs can be compared downstairs. By
  `mapTree_up_injective'`, equal lowered runs come from equal lifted runs.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region mapTree mapTransfer liftPrim)

universe u v

variable {E : Type u → Type u} {F : Type v} {α : Type u} {V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]

theorem runSSA_lift' (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some target)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α) :
    (CFG.Cyclic.runSSA (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
        fun p => pure (treeExitNumber exits p)) =
      mapTree (mapTransfer ULift.up) (region instr env target.erase) :=
  runSSA_lift instr graph exits accepted store env

/-- **The actual mutable RTL run is the lifted elaborated run.** -/
theorem run_lift' (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some target) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α) :
    (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
        fun t => pure (treeExitNumber exits (obs t))) =
      mapTree (mapTransfer ULift.up) (region instr env target.erase) :=
  run_lift instr graph exits accepted closed store env

theorem run_lower' (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some target) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase :=
  run_lower instr graph exits accepted closed store env

/-- **With captures**: lowering the actual mutable RTL run of a packet-closed
table gives the elaborated run at any environment that the store holds,
lifted, at every captured register. -/
theorem run_lower_inputs' {n : Nat} (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborate graph exits captures = some target) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α)
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (captures i)) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase :=
  run_lower_inputs instr graph exits captures accepted closed store env inputs

end Silmaril.Isotope.Bridge.NamedFlat
