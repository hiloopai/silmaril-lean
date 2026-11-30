module

public import Silmaril.Science.Astronomy.Catalogue.Fundamental.Defs
import Lean.Elab.Tactic.Omega

public section

namespace Silmaril.Proofs.Science.Astronomy.Catalogue.Fundamental

open Silmaril.Science.Astronomy.Catalogue.Fundamental

theorem ra_milliarcseconds_lt_turn (ra : RightAscension) :
    ra.milliarcseconds < 1296000000 := by
  have hh := ra.hours.isLt
  have hm := ra.minutes.isLt
  have hs := ra.milliseconds.isLt
  unfold RightAscension.milliarcseconds
  omega

end Silmaril.Proofs.Science.Astronomy.Catalogue.Fundamental
