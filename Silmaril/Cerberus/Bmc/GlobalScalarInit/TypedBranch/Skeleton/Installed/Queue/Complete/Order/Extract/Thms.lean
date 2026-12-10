module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Certificate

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

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
