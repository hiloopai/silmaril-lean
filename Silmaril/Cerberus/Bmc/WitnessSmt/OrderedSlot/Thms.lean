module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.OrderedSlot

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt

open Cat

variable {n : Nat} {x : Fixed n} {w : Choices n}

/-- The existing base witness check supplies active RF typing, value
compatibility, and distinct same-location write clocks. The pinned CAT
checks then force the chosen source to be the latest active write. -/
theorem Fixed.latestSource (valid : (x.witness w).check x.active x.initial = true)
    (order : ∀ {a b}, x.active a = true → x.active b = true → a < b → (RC11.matrix (x.env w) "sb").Holds a b)
    (noRmw : ∀ a, x.active a = true → x.kind a ≠ .rmw)
    (oneSlot : ∀ a b, x.active a = true → x.active b = true → (x.kind a).isWrite = true →
      (x.kind b).isWrite = true → x.sameLoc a b = true)
    {bits : List Bool} (run : RC11.program.evalChecks (x.env w) = .ok bits) (accepted : bits.all id = true)
    {r : Fin n} (ar : x.active r = true) (rr : (x.kind r).isRead = true) :
    RC11.LatestWrite (x.env w) r (w.rf r) ∧ x.value.Allows r (w.rf r) :=
  latestSourceProof valid order noRmw oneSlot run accepted ar rr

end Silmaril.Cerberus.Bmc.WitnessSmt
