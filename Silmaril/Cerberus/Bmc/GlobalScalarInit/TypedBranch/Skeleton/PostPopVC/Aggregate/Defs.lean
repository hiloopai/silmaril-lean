module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Defs

/-! A one-valuation contract for the checked tracked VC slice. The valuation
must be supplied externally; a checked capture does not produce a model. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate

abbrev Valuation := Nat → Bool

/-- Inputs to the actual aggregate (body then memory). In particular the body
list already passed through per-item simplification upstream. This definition
does not identify those inputs with earlier unsimplified or source VCs. -/
def positiveItems (c : Capture) : List Nat := c.body ++ c.memory

def restored (c : Capture) (v : Valuation) : Bool := c.postPop.all v

/-- Checking a tracked query requires both the enqueued assertions and the
active tracker. Queue membership alone is not activation. -/
def tracked (c : Capture) (v : Valuation) : Bool := v c.tracker && c.postTrack.all v

/-- Local semantic obligations in a single valuation. In particular,
`simplified` is not a consequence of the receipt or of shape checking. -/
structure Laws (c : Capture) (v : Valuation) : Prop where
  conjunction : v c.conjunction = (positiveItems c).all v
  negation : v c.negation = !v c.conjunction
  simplified : v c.payload = v c.negation
  implication : v c.installed = (!v c.tracker || v c.payload)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate
