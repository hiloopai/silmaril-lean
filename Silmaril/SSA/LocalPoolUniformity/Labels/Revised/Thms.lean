module

public import Silmaril.SSA.LocalPoolUniformity.Labels.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Labels.Revised.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Concurrent.Thms
import Silmaril.Proofs.SSA.LocalPoolUniformity.Revised

/-! An optional application to Neel Krishnaswami's revised judgments.
All formulas of this model are precise. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Labels

open Ref
open scoped ProdAlg

noncomputable abbrev equalityRev := EqSemRev.pool threads equivariant noInvent w1 localActions

/-- On this model the two pool equalities agree for every pair of labels. -/
theorem ceqIff {Γ l k} {L : LTyR threads.parts Γ l} {N : LTyR threads.parts Γ k}
    {t t' : CTm threads Γ l (.lab k)} :
    CEqLabRev equalityRev L t t' N ↔ CEqLab equality L t t' N := Proofs.ceqIff

theorem validIff {Γ l k} {L : LTyR threads.parts Γ l} {N : LTyR threads.parts Γ k}
    {t : CTm threads Γ l (.lab k)} :
    CValidLabRev L t N ↔ CValidLab L t N :=
  CValidLabRev.iff_pinned precise

theorem roundEqRev : CEqLabRev equalityRev (.prod K K) roundL roundR M := ceqIff.2 roundEq

theorem feedbackNeRev : ¬ CEqLabRev equalityRev K feedbackL feedbackR M :=
  fun h => feedbackNe (ceqIff.1 h)

/-- The unrestricted semantic uniformity field is false in this model. -/
theorem notUnif : ¬ equalityRev.Unif :=
  fun h => feedbackNeRev (CEqLabRev.fixUnif equivariant w1 h pureErase (validIff.2 validExit)
    (validIff.2 validSource) (validIff.2 validTarget) (validIff.2 validErase) roundEqRev)

end SSA.LocalPoolUniformity.Labels
