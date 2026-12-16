module

public import Silmaril.SSA.RefillCalculus.Loop.Thms
public import Silmaril.SSA.AddressSimulation.Endpoints.Thms
public import Silmaril.SSA.ResetSeparation.Thms

/-!
# The local obligation in Neel Krishnaswami's M9

New consequences of the two-color token example for the sequential
calculus, base §4.9 and theory §5.5. See the
[notice](../../../../NOTICES/KrishnaswamiSSA) and the
[comparison](../../../../docs/ssa/ssa-v2/comparisons/resources.md#m9-and-the-rule-for-loops).
-/

public section

namespace SSA.RefillCalculus.Separation

open Ref ResetSeparation ResetSimulation Silmaril.SSA.FixIgnores

local notation "K" => rest (Assn.emp : Assn I [U])

/-- The intermediate equation about removal is already independent
of the original rules, even given the valid round schema. -/
theorem not_removal :
    ¬ Der sg E (.eqLab K (hv Q (remove Q .stoup)) (remove Q .stoup) M) :=
  fun h => not_derivable (AddressSimulation.fix_endpoints substEff precise ⟨trivial, trivial⟩ h
    .stoup (rounds sg).1 (rounds sg).2 (prefixed sg) (defined sg).2 premise)

/-- Equational monotonicity on this example. Its two signatures have
the same contracts, freshness flags and effect algebra. -/
theorem of_bare {j : Judg I E} (h : Der bare E j) : Der sg E j := by
  induction h <;> (rule_by_tag SSA.Ref.Der <;> first | assumption | contradiction)

/-- No signature equation is needed for the local separation. -/
theorem not_removal_bare :
    ¬ Der bare E (.eqLab K (hv Q (remove Q .stoup)) (remove Q .stoup) M) :=
  fun h => not_removal (of_bare h)

/-- The same local equation is true of the original ghost transitions. -/
theorem removal_valid : EqLab K (hv Q (remove Q .stoup)) (remove Q .stoup) M :=
  AddressSimulation.absorption_valid .emp Q machine_laws.1 machine_laws.2.1
    machine_laws.2.2.1 machine_laws.2.2.2 precise

/-- The vacated-space rule derives the equation even over the empty
equation table of the token model. -/
theorem removal_extended :
    Der (extend bare) E (.eqLab K (hv Q (remove Q .stoup)) (remove Q .stoup) M) :=
  removal_absorbs machine_laws.1 machine_laws.2.1 machine_laws.2.2.1 machine_laws.2.2.2 substEff precise

/-- The refill extension of the one-equation signature derives the
loop conclusion separated by the auxiliary clock. -/
theorem loop_extended :
    Der (extend sg) E (.eqLab (M (Γ := [])) loop (hv Q loop) M) :=
  RefillCalculus.fix_ignores machine_laws.1 machine_laws.2.1 machine_laws.2.2.1 machine_laws.2.2.2
    substEff precise ⟨trivial, trivial⟩ .stoup (rounds sg).1 (rounds sg).2 (prefixed sg)
    (defined sg).2 premise

end SSA.RefillCalculus.Separation
