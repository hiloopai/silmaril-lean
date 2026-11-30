module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Erasure

@[expose] public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Interaction

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat Silmaril.SSA.LambdaRTL
open Silmaril.Elgot.ITree (diverge diverge_bind)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Erasure (region_tree)

universe u v

variable {E : Type u → Type u} {F : Type v} {V K α : Type (u + 1)}
variable {n : Nat} [DecidableEq V] [DecidableEq K]
variable (instr : LambdaSSA.Semantics.Interaction.Primitive E F α)

local notation "evalRegion" => LambdaSSA.Semantics.Interaction.region
local notation "bad" => (fun {_} => diverge)

private theorem treeModel_eq : treeModel instr = erasureModel instr bad := rfl

theorem entry_tree (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborate graph exits captures = some target)
    (store : V → Value α) (env : Env α)
    (inputs : ∀ i : Fin n, env i.val = store (captures i)) :
    (graph.entry.evalJump (treeModel instr) store >>= fun p => pure (treeNumber (labelIndex graph.blocks exits) p)) =
      evalRegion instr env target.entry.erase := by
  rw [treeModel_eq]
  simpa only [region_tree] using Erasure.entry_erased instr bad diverge_bind
    graph exits captures accepted store env inputs

theorem step_tree (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborate graph exits captures = some target)
    (label : K) (i : Fin graph.blocks.length)
    (hit : graph.blocks.findFinIdx? (fun item => label == item.1) = some i)
    (store : V → Value α) (env : Env α) (payload : Value α) :
    (CFG.Cyclic.stepSSA (treeModel instr) graph.blocks store (label, payload) >>=
      fun s => pure (s.map id (treeNumber (labelIndex graph.blocks exits)))) =
      (evalRegion instr (extend env payload) (target.block i).erase >>= fun p => pure (.inr p)) := by
  rw [treeModel_eq]
  simpa only [region_tree] using Erasure.step_erased instr bad diverge_bind
    graph exits captures accepted label i hit store env payload

theorem run_tree (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborate graph exits captures = some target)
    (store : V → Value α) (env : Env α)
    (inputs : ∀ i : Fin n, env i.val = store (captures i)) :
    (CFG.Cyclic.runSSA (treeModel instr) graph store >>= fun p => pure (treeExitNumber exits p)) =
      evalRegion instr env target.erase := by
  rw [treeModel_eq]
  simpa only [region_tree] using Erasure.run_erased instr bad diverge_bind
    graph exits captures accepted store env inputs

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Interaction
