module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Standard.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Mixed.Standard

public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed

/-- With the explicit length profile the parsed sources link through
Standard on both selections. No job or successful lookup is assumed. -/
theorem standard (b : Backend) :
    ∃ d : Standard.Linked b.target sources,
      Standard.linkSources b.target sources (profile := options b.target) = .ok d ∧ Installed d :=
  Proofs.standard b

theorem supplied {b : Backend} {d : Standard.Linked b.target sources}
    (ok : Standard.linkSources b.target sources (profile := options b.target) = .ok d) (sign : Bool) :
    Agreement.supplied d (external sign) :=
  Proofs.supplied ok sign

end Silmaril.Logic.Lem.Library.Word.Mixed
