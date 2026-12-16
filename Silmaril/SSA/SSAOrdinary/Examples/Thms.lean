module

public import Silmaril.SSA.SSAOrdinary.Examples.Defs
import Silmaril.Proofs.SSA.SSAOrdinary.Examples

/-! Concrete checks of the comparisons with flat and strict SSA. -/

public section

namespace SSA.Ord.OrdinaryExamples

open Flow Paper
open Example (sig)

/-- In the exact graph both named blocks disappear after (DC2). -/
theorem unused_permissions (b : Lab wide.N) :
    wide.flow.Reach (some b) ∧ ¬ exits.exactIface.flow.Reach (some b) :=
  Proofs.unused_permissions b

/-- The two accumulator rules need a priority for literal uniqueness. -/
theorem case_overlap :
    ∃ s t, Collect sig [] testCase empty s ∧ Collect sig [] testCase empty t ∧
      s ≠ t ∧ Rgn.Eqv s t :=
  Proofs.case_overlap

/-- The executable test and both parent searches on Krishnaswami’s §3.4 loop. -/
theorem computed_idoms :
    Example.iface.checkDominance = true ∧ Example.iface.findIdom Example.loop = some none ∧
      Example.iface.findIdom Example.body = some (some Example.loop) :=
  Proofs.computed_idoms

/-- Dropping reachability from (D2) is false even for a typed, exact, derivable program. -/
theorem no_full_idoms :
    (∃ D, exits.exactIface.Derives (fun _ => True) D) ∧
    ¬ ∃ T : Lab wide.N → wide.Node,
      Rooted T ∧ ∀ b, exits.exactIface.flow.IsIdom (T b) b :=
  Proofs.no_full_idoms

/-- Atomic operands alone do not suffice to start the accumulator. -/
theorem needs_anf :
    atomic (Tm.unit : Tm sig .pure [] .unit) ∧
    (¬ ∃ s, Collect sig [] unitJump empty s) ∧ ∃ s, Compiles unitJump s := by
  refine ⟨rfl, ?_, compiles_exists _⟩
  rintro ⟨_, c⟩
  cases c with | term h => contradiction

end SSA.Ord.OrdinaryExamples
