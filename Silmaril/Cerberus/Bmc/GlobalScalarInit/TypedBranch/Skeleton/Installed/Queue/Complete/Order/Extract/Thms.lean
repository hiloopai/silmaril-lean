module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Values

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
open WitnessSmt InstalledOrder

/-- Exact installed indices, counting candidate complements and both
complete RF occurrences. -/
theorem coverage :
    families.flatten.map Prod.fst = slots ∧ slots.length = 300 ∧ slots.Pairwise (· < ·) :=
  Proofs.coverage

theorem attached : attachedOrder allRows = true := Proofs.attached

theorem admitted : ∃ s, Admits s model := Proofs.admitted

variable {s : Bodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

theorem restrict (sat : Satisfied fs c rs) : Satisfied fs c (select rs) :=
  Proofs.restrict sat

/-- Extract all order equations from 300 positionally attached roots.
Both the table of function bodies and the completion can vary. There
is no assumption on the truth of other roots or on source activity. -/
theorem equations (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u) :
    Equations u.fixed u.choices u.layers :=
  Proofs.extract a link sat p

/-- Add the one-slot order profile only at the latest-writer step. -/
theorem latest (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u)
    (profile : Profile u.fixed 0) {i : Rank} (active : u.fixed.active i = true)
    (read : (u.fixed.kind i).isRead = true) :
    Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i) :=
  InstalledOrder.latest profile (equations a link sat p) active read

/-- Closed signature, attachment and truth from the existing full
certificate. The projection only reads fields of that interpretation. -/
theorem recorded (p : project model chosen = some u) :
    Equations u.fixed u.choices u.layers := Proofs.recorded p

theorem valuesAttached : attachedValues allRows = true :=
  Proofs.valuesAttached

theorem valueCoverage (link : attachedValues rs = true) :
    (selectValues rs).map Prod.fst = 2 :: 18 :: slots ∧
    (selectValues rs).length = 302 ∧ (2 :: 18 :: slots).Pairwise (· < ·) :=
  Proofs.valueCoverage link

theorem restrictValues (sat : Satisfied fs c rs) : Satisfied fs c (selectValues rs) :=
  Proofs.restrictValues sat

/-- The original 300 trees give exact equality for a specified
writer and the interpreted range for an unspecified writer. -/
theorem interpreted (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u)
    (i : Rank) (active : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    ScalarAgreement (s.lower.eval c .e0 .e0) (s.upper.eval c .e0 .e0)
      (u.row i).payload (u.row (u.choices.rf i)).payload :=
  Proofs.interpreted a link sat p i active rd

/-- The two signed int limit roots specialize the payload condition
to the selected value obligation of the projected witness. -/
theorem allows (a : Admits s fs) (link : attachedValues rs = true)
    (sat : Satisfied fs c (selectValues rs)) (p : project fs c = some u)
    (i : Rank) (active : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    u.fixed.value.Allows i (u.choices.rf i) :=
  Proofs.allows a link sat p i active rd

/-- Add the one-slot profile to obtain finite script satisfaction
for the same interpretation’s selectors and clocks. -/
theorem holds (a : Admits s fs) (link : attachedValues rs = true)
    (sat : Satisfied fs c (selectValues rs)) (p : project fs c = some u)
    (profile : Profile u.fixed 0) : (script u.fixed).Holds (encode u.choices) :=
  Proofs.holds a link sat p profile

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
