module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Branches.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Thms
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Branches

/-! # Characterization of the option operations by native equations -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core

namespace Options
variable {D : TypeModel} (e : X D ≃ Option Bool) (M : @Model D fragment)

theorem equations_iff (isa : Bool) :
    (∀ b ∈ equations isa, b.Holds M) ↔
      AgreesAt M (model e) (ref .id) ∧ ∀ row ∈ steps e (.ofModel M) isa, row.holds :=
  Proofs.equations_iff e M isa

theorem specifies (isa : Bool) : Branch.Specifies (table isa) (model e) initial (equations isa) :=
  Proofs.specifies e isa

end Options
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
