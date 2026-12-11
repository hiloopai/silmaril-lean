module

public import Silmaril.Logic.Lem.Scheduling.Execution.Thms
public import Silmaril.Logic.Lem.Standard.Thms

public section

namespace Silmaril.Logic.Lem.Standard.Execution.Proofs

variable {t : Surface.Target}

theorem files {fs p b full rr profile} (ok : linkFiles t fs full rr profile = .ok ⟨p, b⟩) :
    b.files.Executed p.hooks := by
  rw [linkFiles, linkFiles_prepared ok] at ok
  cases h : Elaboration.linkFilesWith p.rules p.types p.hooks fs with
  | error => simp [bind, Except.bind, h] at ok
  | ok v =>
    simp only [bind, Except.bind, h] at ok
    cases Except.ok.inj ok
    exact Elaboration.linkFilesWith_executed h

theorem sources {ss full rr profile} {d : Linked t ss} (ok : linkSources t ss full rr profile = .ok d) :
    d.development.files.Executed d.prepared.hooks := by
  unfold linkSources at ok
  split at ok
  · cases ok
  rename_i fs _
  cases h : linkFiles t fs full rr profile with
  | error => rw [h] at ok; cases ok
  | ok batch =>
    cases batch
    rw [h] at ok
    cases Except.ok.inj ok
    exact files h

end Silmaril.Logic.Lem.Standard.Execution.Proofs
