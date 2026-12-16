module

public import Silmaril.Calculi.MLIRSSA.Ordered.Exits.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Exits.Execution

/-! # Validation with separate success and fault exits in lexical and ordinary SSA -/

public section

namespace Silmaril.MLIRSSA.Ordered.Exits

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.CalculusInstitution

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {b : Row V}

/-- A fault exits through label one with the diagnostic and state at failure.
Success exits through label zero with the complete result tuple and final state. -/
theorem tree_value (c : Block D g b) (env : Env M g) (s : M.State) :
    (interpretation M).interpL (tree c).tr (.unit, (env, s)) =
      ({tag (run M c env s)} : Set ((PEmpty ⊕ M.Fault × M.State) ⊕ (Data M b × M.State))) :=
  Proofs.tree_value M c env s

/-- An independently produced lexical region may use arbitrary control.
Equality with the reference checks exactly its set of finite exits. -/
theorem candidate_iff (c : Block D g b) (r : SSA.Rgn (sig D) [frame g] (exits b)) :
    (interpretation M).interpL r.tr = (interpretation M).interpL (tree c).tr ↔
      ∀ (env : Env M g) (s : M.State), (interpretation M).interpL r.tr (.unit, (env, s)) =
        ({tag (run M c env s)} : Set ((PEmpty ⊕ M.Fault × M.State) ⊕ (Data M b × M.State))) :=
  ⟨fun h env s => (congrFun h _).trans (tree_value M c env s),
    fun h => funext fun ⟨_, env, s⟩ => (h env s).trans (tree_value M c env s).symm⟩

theorem tree_satisfaction (c d : Block D g b) :
    (interpretation M).interpL (tree c).tr = (interpretation M).interpL (tree d).tr ↔
      run M c = run M d :=
  Proofs.tree_eq M c d

/-- Nesting the checked ordinary program has the same relational behavior
as the tree, by strict normalization and dominance recovery. -/
theorem graph_eq_tree (c : Block D g b) :
    (interpretation M).interpL ((graph c).der.reg (graph c).prog).tr =
      (interpretation M).interpL (tree c).tr := by
  erw [graph, SSA.Ord.SRgn.reg_erase]
  exact (interpretation M).sound_lab (tree c).strict_eqv

theorem graph_satisfaction (c d : Block D g b) :
    (interpretation M).interpL ((graph c).der.reg (graph c).prog).tr =
      (interpretation M).interpL ((graph d).der.reg (graph d).prog).tr ↔ run M c = run M d := by
  rw [graph_eq_tree, graph_eq_tree]
  exact tree_satisfaction M c d

open Ordered.Institution

variable {S : Institution.Signature V}

theorem linked_tree (N : Model S.op) (p : Sentence (blocks V) S) :
    ((Freyd.lexical.inFamily world).room (sig S.op)).Sat (standard N)
      ⟨_, sigMap p.link, treeEquation p.source p.equation⟩ ↔ ((source V).room S).Sat ⟨N⟩ p := by
  change (Freyd.lexical.inFamily world).Holds ((native.reduct (sigMap p.link)).obj (standard N)) _ ↔ _
  rw [standard_reduct]
  exact tree_satisfaction (reduct p.link N) p.equation.lhs p.equation.rhs

theorem linked_graph (N : Model S.op) (p : Sentence (blocks V) S) :
    ((Freyd.program.inFamily world).room (sig S.op)).Sat (standard N)
      ⟨_, sigMap p.link, graphEquation p.source p.equation⟩ ↔ ((source V).room S).Sat ⟨N⟩ p := by
  change (Freyd.program.inFamily world).Holds ((native.reduct (sigMap p.link)).obj (standard N)) _ ↔ _
  rw [standard_reduct]
  exact graph_satisfaction (reduct p.link N) p.equation.lhs p.equation.rhs

end Silmaril.MLIRSSA.Ordered.Exits
