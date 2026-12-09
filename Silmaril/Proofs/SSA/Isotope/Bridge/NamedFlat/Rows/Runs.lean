module

public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest

/-! # Proofs: capture-exposing elaboration, actual runs -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open Silmaril.Elgot.ITree (diverge diverge_bind)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Erasure (region_tree)
open LambdaSSA.Semantics.Interaction (Primitive region mapTree mapTransfer liftPrim)

section Default

universe v w

variable {V K : Type w} {F : Type v} {n : Nat} [DecidableEq V] [DecidableEq K]

theorem elaborate_eq_elaborateWith (graph : CFG V K F) (exits : List K) (captures : Fin n → V) :
    elaborate graph exits captures = elaborateWith (fun p => blockNames p) graph exits captures := rfl

/-- With no captures, the capture-exposing mode is the default elaboration. -/
theorem elaborateCaptures_nil (graph : CFG V K F) (exits : List K) :
    elaborateCaptures graph exits (Fin.elim0 : Fin 0 → V) = elaborate graph exits Fin.elim0 := by
  rw [elaborate_eq_elaborateWith, elaborateCaptures]
  congr 1

/-- Every block elaborated from a one-request RTL table is a syntactic
one-request block, in any row environment. -/
theorem elaborateWith_oneRequest (rows : V → Names V (n + 1)) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateWith rows graph exits captures = some g)
    (hone : graph.oneRequestBlocks = true) (j : Fin graph.blocks.length) :
    LambdaSSA.Acyclic.FlatLetCase.oneRequestBlock (g.block j) = true := by
  simp only [elaborateWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, -, blocks, hblocks, rfl⟩ := accepted
  have hj := tabulate_some _ _ hblocks j
  refine body_oneRequest _ _ _ ?_ hj
  simp only [CFG.oneRequestBlocks, List.all_eq_true] at hone
  exact hone _ (List.getElem_mem _)

end Default

universe u v

variable {E : Type u → Type u} {F : Type v} {α : Type u} {V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]

/-- **Lexical simulation**, capture-exposing mode, in the weak-tree model. -/
theorem runSSA_tree_captures {n : Nat} (instr : Primitive E F (ULift.{u + 1} α)) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateCaptures graph exits captures = some target)
    (store : V → Value (ULift.{u + 1} α)) (env : Env (ULift.{u + 1} α))
    (inputs : ∀ i : Fin n, env i.val = store (captures i)) :
    (CFG.Cyclic.runSSA (treeModel instr) graph store >>= fun p => pure (treeExitNumber exits p)) =
      region instr env target.erase := by
  have e : treeModel instr = erasureModel instr (fun {_} => diverge) := rfl
  rw [e]
  simpa only [region_tree] using Proofs.SSA.Isotope.Bridge.NamedFlat.Erasure.run_erasedCaptures instr
    (fun {_} => diverge) diverge_bind graph exits captures accepted store env inputs

/-- **The actual mutable run**, capture-exposing mode with read-only
captures: lowered, it is the elaborated graph's run under the small
primitive. -/
theorem run_lower_captures {n : Nat} (instr : Primitive E F α) (graph : CFG V K F) (exits : List K)
    (captures : Fin n → V) {target : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateCaptures graph exits captures = some target)
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α)
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (captures i)) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase := by
  have h : (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) graph store >>=
      fun t => pure (treeExitNumber exits (obs t))) = mapTree (mapTransfer ULift.up) (region instr env target.erase) := by
    rw [← (runSSA_tree_captures _ graph exits captures accepted store (fun i => (env i).map ULift.up) inputs).trans
      (LambdaSSA.Semantics.Interaction.region_lift' instr env _),
      ← CFG.Cyclic.Captures.run_readOnly_obs _ graph _ hro store, map_eq_pure_bind, bind_assoc]
    simp only [pure_bind]
  rw [h]
  exact LambdaSSA.Semantics.Interaction.mapTree_down_up' _

end Silmaril.Isotope.Bridge.NamedFlat
