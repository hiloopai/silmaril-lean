module

public import Silmaril.Calculi.ForspCategory.Examples.Thms
public import Silmaril.Calculi.ForspCategory.Observation.Thms
public import Silmaril.Calculi.ForspCategory.TreeInstitution.Thms
import Silmaril.Proofs.Calculi.ForspCategory.TreeExample

/-! # Observations and distinctions between open Forsp computations -/

public section
namespace Silmaril.Calculi.ForspCategory.Examples

open Forsp ForspTyped Elgot CategoryTheory

/-- These streams have identical open trees and hence agree for every Elgot handler. -/
theorem open_quote_literal {A : Signature} (M : Model A) (d : A.D) :
    M.openSat (.eq (Program.quote (.data d)) (literal A d)) :=
  Proofs.open_quote_literal M d

/-- The nested dynamic computation and the fault are branches of the same open arrow. -/
example : ForspITree.Returns Replies
    ((ForspElgot.openTree rules).semantics.map (invoke.seq suffix).arrow (.ok initial)) (.ok finalState) := by
  rw [openTree_ok]
  exact ForspITree.returns_iff.mpr ⟨9, computed⟩

example : ForspITree.Returns Replies
    ((ForspElgot.openTree rules).semantics.map (invoke.seq suffix).arrow (.ok initial)) (.error (.underflow, changed)) := by
  rw [openTree_ok]
  exact ForspITree.returns_iff.mpr ⟨2, failed⟩

/-- A projected equation of actual programs fails in the open institution. -/
theorem projected_not_open :
    projected.Sat (.eq Program.skip (suffix.seq suffix)) ∧
      ¬ projected.openSat (.eq Program.skip (suffix.seq suffix)) :=
  ⟨projected_not_congruence.1, fun h =>
    projected_not_congruence.2 (projected.sat_of_open (projected.open_eq_seq h rfl))⟩

/-- Even testing all primitive specifications can lose information on
arbitrary trees. A pending request before silent divergence is visible. -/
noncomputable def requestThenDiverge : ForspITree.Tree Bool Nat Bool Nat :=
  ITree.vis (.prim true initial) fun _ => ITree.diverge

theorem distinct_open_trees : requestThenDiverge ≠ ITree.diverge :=
  ITree.vis_ne_diverge _ _

example : ITree.TraceLE ITree.diverge requestThenDiverge ∧
    ¬ ITree.TraceLE requestThenDiverge ITree.diverge :=
  ⟨ITree.traceLE_diverge _, fun h => distinct_open_trees (h.antisymm (ITree.traceLE_diverge _))⟩

theorem same_finite_returns (s : PrimSpec Bool Nat Bool Nat) (r : Partial.Outcome Bool Nat Bool Nat) :
    ForspITree.Returns s requestThenDiverge r ↔ ForspITree.Returns s ITree.diverge r := by
  simp [requestThenDiverge, ForspITree.returns_vis]

end Silmaril.Calculi.ForspCategory.Examples
