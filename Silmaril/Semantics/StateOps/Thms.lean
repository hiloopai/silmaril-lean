module

public import Silmaril.Semantics.StateOps.Defs
import Silmaril.Proofs.Semantics.StateOps.Soundness

public section
namespace Silmaril.Semantics.StateOps

open Function.Effects (Refines)

variable {Node ABI Effect Place Location State Observation : Type} [DecidableEq Location]
variable {site : Site Node ABI Effect} {layout : Layout Place} {locate : Place → Nat → Location}
variable {recognize : Node → Nat → Option (Footprint Location)} {footprint : Footprint Location}

theorem check_sound (checked : site.check layout locate recognize = some footprint) :
    site.footprint layout locate = some footprint ∧ recognize site.caller site.address = some footprint :=
  Proofs.Semantics.StateOps.check_sound checked

/-- A checked footprint transfers executable observations admitted by the model
to its site contract, under that model's obligations. -/
theorem refines_of_check
    (model : Model Node ABI Effect Place Location State Observation layout locate recognize site)
    (checked : site.check layout locate recognize = some footprint) :
    Refines (fun before after obs =>
      (model.obligations before).Hold ∧ model.execute before after obs) model.contract :=
  Proofs.Semantics.StateOps.refines_of_check model checked

end Silmaril.Semantics.StateOps
