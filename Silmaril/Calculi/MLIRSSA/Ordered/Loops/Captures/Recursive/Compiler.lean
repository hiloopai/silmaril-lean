module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Semantics
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Syntax
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Compiler

/-! # Validate recursive SCF programs at any nesting depth -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR
open Traces (source target start Observation treeObserves observes)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ R : Ctx}
  (c : Block O Γ (.yield R)) (x : Arith.Env Γ) (s : M.State)

/-- Lexical evaluation agrees with isolated grouped code even on
replies that the primitive relation does not admit. -/
theorem close_eq : source M (close c) (input M x) s = behavior M c x s :=
  Proofs.close_eq M c x s

theorem lower_tree : target M (lower c) (input M x) s = behavior M c x s :=
  (Traces.lower_tree M (close c) (input M x) s).trans (close_eq M c x s)

theorem lower_iff (o : Observation M (row R)) :
    treeObserves (target M (lower c) (input M x) s) o ↔ treeObserves (behavior M c x s) o := by
  rw [lower_tree]

theorem machine_iff (o : Observation M (row R)) :
    observes (start M (close c) (input M x) s) o ↔ treeObserves (behavior M c x s) o :=
  (Traces.lower_iff M (close c) (input M x) s o).symm.trans (lower_iff M c x s o)

theorem infinite_iff :
    InfiniteTrace Traces.Moves (start M (close c) (input M x) s) ↔
      (Traces.system M (row R)).Div (behavior M c x s) := by
  rw [← lower_tree]
  exact (Traces.lower_div_iff M (close c) (input M x) s).symm

theorem finite_eq :
    (interpretation M).interp (lower c) (.unit, (input M x, s)) = Traces.outputs M (behavior M c x s) := by
  rw [← lower_tree, Traces.target_outputs]

/-- An independent term can be compared at every target input. -/
theorem candidate_iff (t : Program (Instr O) [row Γ] (row R)) :
    (∀ e s o, treeObserves (target M t e s) o ↔ treeObserves (target M (lower c) e s) o) ↔
      (∀ x s o, treeObserves (target M t (input M x) s) o ↔ treeObserves (behavior M c x s) o) := by
  rw [(input_surjective M (I := Γ)).forall]
  simp only [lower_tree]

theorem validate_candidate {t : Program (Instr O) [row Γ] (row R)} (h : SSA.Eqv t (lower c)) :
    target M t (input M x) s = behavior M c x s :=
  (congrFun ((Traces.free M).interp.sound h) _).trans (lower_tree M c x s)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
