module

public import Silmaril.SSA.StandardResetLoop.Round.Thms
public import Silmaril.SSA.StandardResetLoop.Observation.Thms
import Silmaril.Proofs.SSA.StandardResetLoop.Invariant
import Silmaril.Proofs.SSA.StandardResetLoop.Witness

/-!
# Nonadmissibility of precise fix-ignores for the five standard contracts

New syntactic result about **Neel Krishnaswami**'s *ssa-v2*, base §4.9.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[comparison](../../../docs/ssa/ssa-v2/comparisons/standard-reset-loop.md).
-/

public section
namespace SSA.StandardResetLoop
open StandardReset Ref SepAlg Silmaril.SSA.FixIgnores

/-- Every rule of the original calculus, including both simulation
cases, preserves the test at every compatible frame. -/
theorem respects {j} (d : Der sg E j) : Test j := Proofs.invariant d

/-- The same inhabited heap admits renewed progress only on the left. -/
theorem distinguishes :
    Productive (loop.den sample .unit) ((Heap.single 0 (.num 0)).union (edge 1 2)) ∧
    ¬ Productive ((hv wide loop).den sample .unit) ((Heap.single 0 (.num 0)).union (edge 1 2)) :=
  Proofs.distinguishes

/-- No choice of output contract permits this derivation. -/
theorem not_derived (J : LTyR I ctx L) : ¬ Der sg E (.eqLab J loop (hv wide loop) header) := by
  intro d
  exact distinguishes.2 ((respects d sample .unit _ inhabited _ _ (join_emp _)).1.mp distinguishes.1)

/-- Both endpoints are defined and the printed round equation is
derivable. Nominal equality holds, but the loop equation is underivable. -/
theorem separation :
    Silmaril.SSA.FixIgnores.Precise wide ∧
    Der sg E (.eqLab exits modified (hv wide modified) header) ∧
    Der sg E (.lab .part header loop header) ∧
    Der sg E (.lab .part header (hv wide loop) header) ∧
    EqLab header loop (hv wide loop) header ∧
    ¬ Der sg E (.eqLab header loop (hv wide loop) header) :=
  ⟨precise,premise,endpoints.1,endpoints.2,agreement.1,not_derived header⟩

end SSA.StandardResetLoop
