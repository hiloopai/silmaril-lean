module

public import Silmaril.Calculi.Forth.Denotation.Relational.Defs
public import Silmaril.Calculi.Forth.Denotation.Paths.Thms
public import Silmaril.Calculi.Forth.Denotation.Tree.Thms
import Silmaril.Proofs.Calculi.Forth.Denotation.Relational

/-! # Exact finite observations of open Forth computations -/

public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot
open scoped Elgot.Nondet

variable {A N P W : Type} (rules : Rules A N P) (spec : PrimSpec A P W)

/-- All and only finite terminal executions, with the full store even on error.
Primitive relations need not be total, deterministic or finitely branching. -/
theorem mem_denote (c : Config A N P W) (o : Reply A W) :
    o ∈ₘ denote rules (relational spec) c ↔ Exec rules spec c o :=
  Proofs.mem_denote rules spec c o

theorem mem_code (ws : Code A N P) (st : Store A W) (o : Reply A W) :
    o ∈ₘ code rules (relational spec) ws st ↔ Exec rules spec (.start ws st.stack st.world) o :=
  mem_denote rules spec _ o

/-- Independent tree paths and the powerset fold give the same finite observations. -/
theorem mem_fold_tree (c : Config A N P W) (o : Reply A W) :
    o ∈ₘ ITree.Interpret.fold (eventHandler (relational spec)) (tree rules c) ↔
      Returns spec (tree rules c) o := by
  rw [fold_tree, mem_denote, returns_iff]

/-- Forgetting the world and the faulting stack recovers the original machine. -/
theorem eval_iff_mem (M : Machine A N P) (c : Config A N P W) (o : Outcome A) :
    Eval M c.state o ↔ ∃ r, r ∈ₘ denote (.ofMachine M) (relational (graph (pureHandler M))) c ∧
      r.outcome = o := by
  simp only [mem_denote, ← eval_ofMachine]

/-- Exhaustion at every budget characterizes divergence for the original total machine. -/
theorem mayDiverge_ofMachine (M : Machine A N P) (c : Config A N P W) :
    MayDiverge (graph (pureHandler M)) (tree (.ofMachine M) c) ↔ ∀ n, M.run n c.state = none :=
  mayDiverge_iff.trans (diverges_ofMachine M c)

end Silmaril.Calculi.Forth.Denotation
