module

public import Silmaril.Logic.Milawa.Level10.Live.Fast.Atomic.Defs
import Silmaril.Proofs.Logic.Milawa.Level10.Live.Fast.Atomic

public section

namespace Silmaril.Milawa.Level10.Live.Fast.Atomic

open ClauseRewrite.Live (Control Eqset)
open Level8 (Hypbox)

/-- Searching the fast row image yields the representative of the first
matching slow spoke. Each row must have its representative as every
spoke's LHS, as in the source EQSET invariant. -/
theorem lookup_ofSlow (rows : List Eqset) (term : Term) (wellFormed : rows.all coherent = true) :
    lookup (rows.map FastEqset.ofSlow) term =
      (rows.findSome? (·.lookup term)).map (·.ends.lhs) :=
  Proofs.lookup_ofSlow rows term wellFormed

/-- A reached fast step computes the same image as the typed slow step.
Both start at the computed assumption database. -/
theorem takeStep_image {ctrl : Control} {term : Term} {box : Hypbox} {step : Step}
    (computed : takeStep ctrl term box = some step) :
    (Live.takeEvidence ctrl term box).map Step.ofEvidence = some step :=
  Proofs.takeStep_image computed

/-- Every completed atomic fast sweep computes the same closure flag,
reversed residual and ordered force vector as the live summary. -/
theorem sweep_eq {ctrl : Control} {todo done : List Term} {forces : List Formula}
    {summary : Summary} (computed : Atomic.sweep ctrl todo done forces = some summary) :
    Fast.sweep ctrl todo done forces = some summary :=
  Proofs.sweep_eq computed

end Silmaril.Milawa.Level10.Live.Fast.Atomic
