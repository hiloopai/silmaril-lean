module

public import Silmaril.Logic.Lem.Scheduling.Execution.Thms
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Scheduling.Execution.Standard

/-! # Compiler equations at both Standard entry points -/

public section

namespace Silmaril.Logic.Lem.Standard
variable {t : Surface.Target}

theorem linkFiles_executed {fs p b full rr profile} (ok : linkFiles t fs full rr profile = .ok ⟨p, b⟩) :
    b.files.Executed p.hooks :=
  Execution.Proofs.files ok

theorem linkSources_executed {ss full rr profile} {d : Linked t ss} (ok : linkSources t ss full rr profile = .ok d) :
    d.development.files.Executed d.prepared.hooks :=
  Execution.Proofs.sources ok

end Silmaril.Logic.Lem.Standard
