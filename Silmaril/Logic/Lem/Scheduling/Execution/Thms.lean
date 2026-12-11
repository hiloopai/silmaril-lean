module

public import Silmaril.Logic.Lem.Scheduling.Execution.Defs

import Silmaril.Proofs.Logic.Lem.Scheduling.Execution

/-! # Recovering the actual jobs of a successful link -/

public section

namespace Silmaril.Logic.Lem.Elaboration

variable {t : Surface.Target} {reg : Registry} {w v : World} {hooks : Hooks w.rules w.types}
  {f : Surface.File} {fs : List Surface.File} {n : Nat}

theorem elaborateFileWith_executed {ready} {a : TypedFile t reg w f v}
    (ok : elaborateFileWith t reg w hooks f ready = .ok ⟨v, a⟩) :
    compileWith (fileBudget f) w hooks a.jobs = .ok ⟨v, a.code⟩ :=
  Scheduling.Execution.Proofs.file ok

theorem buildWith_executed {b : Build t reg w fs} (ok : buildWith t reg w hooks n fs = .ok b) :
    b.files.Executed hooks :=
  Scheduling.Execution.Proofs.build ok

theorem linkFilesWith_executed {r D} {h : Hooks (some r) D} {b : DevelopmentWith r D fs}
    (ok : linkFilesWith r D h fs = .ok b) : b.files.Executed h :=
  Scheduling.Execution.Proofs.link ok

/-- Recover the exact file entry point from the original text, for any policy. -/
theorem linkSourcesWith_files {r D h ss} {d : SourceDevelopmentWith r D ss}
    (ok : linkSourcesWith r D h ss = .ok d) : linkFilesWith r D h d.inputs = .ok d.development :=
  Scheduling.Execution.Proofs.sources ok

theorem compileWith_install_tail {fuel s d p jobs} {i : CheckedInstallation w s d p} {provided}
    {rest : Code i.world jobs v}
    (h : compileWith fuel w hooks (.install s d p :: jobs) = .ok ⟨v, .install i provided rest⟩) :
    compileWith fuel i.world (hooks.forward i.extension) jobs = .ok ⟨v, rest⟩ :=
  Scheduling.Execution.Proofs.install_tail h

end Silmaril.Logic.Lem.Elaboration
