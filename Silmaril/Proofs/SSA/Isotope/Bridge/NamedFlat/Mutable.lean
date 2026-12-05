module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut.Thms
import Silmaril.Semantics.ITree.Thms

/-! # Proofs: actual mutable RTL runs through register versioning -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region)

universe u v

variable {E : Type u → Type u} {F : Type v} {V K α : Type (u + 1)} {n : Nat} [DecidableEq V] [DecidableEq K]

/-- **The actual mutable run is the versioned elaboration's run.** -/
theorem mutable_run_tree_proof (instr : Primitive E F α) (source : CFG V K F) (exits : List K) (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some target)
    (store : V → Value α) (env : Env α) (inputs : ∀ i : Fin n, env i.val = store (names i)) :
    (CFG.Cyclic.run (treeModel instr) source store >>= fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase := by
  have run := CFG.Cyclic.Versioning.run_commutes (treeModel instr) ⟨fun _ _ => rfl⟩ source (fun p => store p.1)
  rw [← compile_run_tree instr source exits names accepted (fun p => store p.1) env inputs, ← run]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- **Observable registers**: reading the selected registers into each exit
payload (`LiveOut.attach`) runs the original mutable table and projects its
actual final store. -/
theorem mutable_run_tree_liveOut_proof (instr : Primitive E F α) (source : CFG V K F) (fields : K → List V)
    (exits : List K) (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG F
      (CFG.Cyclic.Versioning.compile (CFG.Cyclic.LiveOut.attach fields source)).blocks.length exits.length n}
    (accepted : compile (CFG.Cyclic.LiveOut.attach fields source) exits names = some target)
    (store : V → Value α) (env : Env α) (inputs : ∀ i : Fin n, env i.val = store (names i)) :
    (CFG.Cyclic.run (treeModel instr) source store >>= fun t =>
        pure (treeExitNumber exits (obs (CFG.Cyclic.LiveOut.project (treeModel instr) fields t)))) =
      region instr env target.erase := by
  rw [← mutable_run_tree_proof instr _ exits names accepted store env inputs,
    CFG.Cyclic.LiveOut.run_project]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

end Silmaril.Isotope.Bridge.NamedFlat
