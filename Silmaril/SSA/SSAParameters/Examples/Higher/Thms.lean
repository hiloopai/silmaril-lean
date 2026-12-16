module

public import Silmaril.SSA.SSAParameters.Examples.Higher.Defs
import Silmaril.Proofs.SSA.SSAParameters.Escape

/-! A saved label escapes its maker and retains the argument of that invocation. -/

public section

namespace SSA.Parameters.Higher.Examples

theorem reachable (direct : Bool) (b : Block) : (escape direct).flow.Reach (some b) :=
  Proofs.reachable direct b

theorem layout : (escape false).Layout parent :=
  Proofs.layout

theorem no_direct_layout (D : Block → Option Block) : ¬ (escape true).Layout D :=
  Proofs.no_direct_layout D

theorem check_escape : (escape false).check = true :=
  ((escape false).check_iff (reachable false)).mpr ⟨parent, layout⟩

theorem reject_direct : (escape true).check ≠ true := by
  intro h
  obtain ⟨D, hD⟩ := ((escape true).check_iff (reachable true)).mp h
  exact no_direct_layout D hD

theorem no_static_edge : ¬ (escape false).flow.edge (some .receiver) .saved := by
  simp [Ord.Flow.edge, Program.flow, Program.names, escape, Expr.names]

/-- The saved invocation returns the maker's input, even for a closure-valued input. -/
theorem saved_value (k : Nat) (v : (escape false).Value) :
    (escape false).run (k + 4) v = some v :=
  Proofs.saved_value k v

end SSA.Parameters.Higher.Examples
