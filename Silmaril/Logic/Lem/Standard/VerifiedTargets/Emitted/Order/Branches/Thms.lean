module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Thms
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches

/-! # Characterization of the ordering operations by native equations -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core

namespace Order
open ToIsabelle.Basic.Order
variable {D : TypeModel} (e : X D ≃ carrier.{0}.val) (M : @Model D fragment)

theorem equations_iff (isa : Bool) :
    (∀ b ∈ equations isa, b.Holds M) ↔ ∀ row ∈ steps e (.ofModel M) isa, row.holds :=
  Proofs.equations_iff e M isa

theorem specifies (isa : Bool) : Branch.Specifies (table isa) (model e) base (equations isa) :=
  Proofs.specifies e isa

end Order
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
