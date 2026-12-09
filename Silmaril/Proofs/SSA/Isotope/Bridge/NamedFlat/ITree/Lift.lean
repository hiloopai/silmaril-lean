module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Thms

/-! # Proofs: named RTL runs at a lifted small carrier -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region mapTree mapTransfer liftPrim)

universe u v

variable {E : Type u → Type u} {F : Type v} {α : Type u} {V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]

/-- The lexical RTL run at the lifted carrier is the lifted run of the
elaborated graph. -/
theorem runSSA_lift (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some target)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α) :
    (CFG.Cyclic.runSSA (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
        fun p => pure (treeExitNumber exits p)) =
      mapTree (mapTransfer ULift.up) (region instr env target.erase) :=
  (run_tree _ graph exits Fin.elim0 accepted store (fun i => (env i).map ULift.up) (fun i => i.elim0)).trans
    (LambdaSSA.Semantics.Interaction.region_lift' instr env _)

/-- The mutable RTL run of a packet-closed table at the lifted carrier is the
lifted run of the elaborated graph. -/
theorem run_lift (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some target) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α) :
    (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
        fun t => pure (treeExitNumber exits (obs t))) =
      mapTree (mapTransfer ULift.up) (region instr env target.erase) := by
  rw [← runSSA_lift instr graph exits accepted store env,
    ← CFG.Cyclic.RoundTrip.run_packetClosed_obs _ graph closed store, map_eq_pure_bind, bind_assoc]
  simp only [pure_bind]

/-- **Downstairs reading of the mutable RTL run**: lowering the RTL run gives
exactly the elaborated graph's run under the original primitive. -/
theorem run_lower (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some target) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase := by
  rw [run_lift instr graph exits accepted closed store env]
  exact LambdaSSA.Semantics.Interaction.mapTree_down_up' _

/-- With captures: the lexical RTL run at the lifted carrier is the lifted
elaborated run, when the store holds the lifted environment at every
captured register. -/
theorem runSSA_lift_inputs {n : Nat} (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborate graph exits captures = some target)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α)
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (captures i)) :
    (CFG.Cyclic.runSSA (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
        fun p => pure (treeExitNumber exits p)) =
      mapTree (mapTransfer ULift.up) (region instr env target.erase) :=
  (run_tree _ graph exits captures accepted store (fun i => (env i).map ULift.up) inputs).trans
    (LambdaSSA.Semantics.Interaction.region_lift' instr env _)

theorem run_lower_inputs {n : Nat} (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborate graph exits captures = some target) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α)
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (captures i)) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase := by
  have h : (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
      fun t => pure (treeExitNumber exits (obs t))) = mapTree (mapTransfer ULift.up) (region instr env target.erase) := by
    rw [← runSSA_lift_inputs instr graph exits captures accepted store env inputs,
      ← CFG.Cyclic.RoundTrip.run_packetClosed_obs _ graph closed store, map_eq_pure_bind, bind_assoc]
    simp only [pure_bind]
  rw [h]
  exact LambdaSSA.Semantics.Interaction.mapTree_down_up' _

end Silmaril.Isotope.Bridge.NamedFlat
