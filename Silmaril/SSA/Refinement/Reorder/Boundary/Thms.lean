module

public import Silmaril.SSA.Refinement.Reorder.Boundary.Defs
import Silmaril.Proofs.SSA.Refinement.Reorder.Boundary

/-! Totality in Neel Krishnaswami's fork-past rule. Independent witness
using the SC token machine from *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Boundary

open Pool Nom SepAlg Machine.DetCounter Observations.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

/-- A named fitting start. The fresh child returns in two internal steps. -/
theorem child_result :
    Start idle {0, 1} Tbl.nil 0 owned none PUnit.unit ∧
    Fits sem (Cfg.one Tbl.nil 0 early owned none) (idle.part PUnit.unit) ∧
    ∃ B τ, (sys (mach ℕ) sem idle).SReach
      ({0, 1}, Cfg.one Tbl.nil 0 early owned none, .unit) (B, τ, .unit) ∧
      τ.out.val 2 = some (PUnit.unit, emp) :=
  Proofs.child_result

/-- Even the finite comparison fails. Coverage would have to preserve the child result. -/
theorem fails_without_totality :
    Machine.Acts ((mach ℕ).LocalNode PUnit) (⊥ : Program) ∧
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) ∅ early owned ∧
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) ∅ late owned ∧
    ¬ ShowsFinS (mach ℕ) sem (fun _ => ∅) ∅ early late owned :=
  Proofs.fails_without_totality

end SSA.Refinement.Reorder.Boundary
