module

public import Silmaril.Science.Astronomy.Catalogue.Fundamental.Defs
import Silmaril.Proofs.Science.Astronomy.Catalogue.Fundamental.Normalization

public section

namespace Silmaril.Science.Astronomy.Catalogue.Fundamental

/-- Guarded RA digits always normalize into the half-open interval for one turn,
in milliarcseconds. The lower endpoint is zero by the natural-number codomain. -/
theorem RightAscension.milliarcseconds_lt_turn (ra : RightAscension) :
    ra.milliarcseconds < 1296000000 :=
  Proofs.Science.Astronomy.Catalogue.Fundamental.ra_milliarcseconds_lt_turn ra

end Silmaril.Science.Astronomy.Catalogue.Fundamental
