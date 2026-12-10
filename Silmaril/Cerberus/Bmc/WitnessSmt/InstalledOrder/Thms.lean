module

public import Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Thms
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.InstalledOrder

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder
open Cat

variable {n tid : Nat} {x : Fixed n} {z : Choices n} {d : Layers n}
  (p : Profile x tid) (h : Equations x z d) {i : Fin n}

include p h

/-- The hb/eco diagonals force all active RF, co and fr steps forward. -/
theorem forward : RC11.ForwardInputs (x.env z) := Proofs.forward p h

/-- Every active read selects the unique latest active write in rank
order. No payload or local CAT verdict is required. -/
theorem latest (ar : x.active i = true) (rd : (x.kind i).isRead = true) :
    RC11.LatestWrite (x.env z) i (z.rf i) := Proofs.latest p h ar rd

/-- The explicit initializer intervenes even with an empty store prefix. -/
theorem ordinary (ar : x.active i = true) (rd : (x.kind i).isRead = true) :
    0 < (z.rf i).val := Proofs.ordinary p h ar rd

/-- Add only the selected value obligations to obtain full finite
acceptance, retaining the supplied selectors and all clocks. -/
theorem passes (values : ∀ r, x.active r = true → (x.kind r).isRead = true → x.value.Allows r (z.rf r)) :
    Passes x z := Proofs.passes p h values

end Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder
