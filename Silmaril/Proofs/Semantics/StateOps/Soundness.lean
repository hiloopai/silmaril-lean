module

public import Silmaril.Semantics.StateOps.Defs

public section
namespace Silmaril.Proofs.Semantics.StateOps

open Silmaril.Semantics.StateOps
open Silmaril.Semantics.Function.Effects (Refines)

variable {Node ABI Effect Place Location State Observation : Type} [DecidableEq Location]
variable {site : Site Node ABI Effect} {layout : Layout Place} {locate : Place → Nat → Location}
variable {recognize : Node → Nat → Option (Footprint Location)} {footprint : Footprint Location}

theorem check_sound (checked : site.check layout locate recognize = some footprint) :
    site.footprint layout locate = some footprint ∧ recognize site.caller site.address = some footprint := by
  cases h : site.footprint layout locate with
  | none => simp [Site.check, h] at checked
  | some expected =>
    by_cases observed : recognize site.caller site.address = some expected
    · have eq : expected = footprint := by simpa [Site.check, h, observed] using checked
      exact ⟨congrArg some eq, eq ▸ observed⟩
    · simp [Site.check, h, observed] at checked

theorem refines_of_check
    (model : Model Node ABI Effect Place Location State Observation layout locate recognize site)
    (checked : site.check layout locate recognize = some footprint) :
    Refines (fun before after obs =>
      (model.obligations before).Hold ∧ model.execute before after obs) model.contract :=
  let ⟨expected, observed⟩ := check_sound checked
  fun {_ _ _} h => model.contractSound footprint expected ⟨h.1, model.recognizeSound footprint observed h⟩

end Silmaril.Proofs.Semantics.StateOps
