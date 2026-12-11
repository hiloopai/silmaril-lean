module

public import Silmaril.Logic.Lem.Numeric.Class.Whole.Defs
public import Silmaril.Logic.Lem.Numeric.Class.Standard
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Proofs.Logic.Lem.Numeric.Class.Whole.Installation

/-! # Connecting checked length classes to the common Whole reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole
open Elaboration (World Extension Scope Publication Job CheckedInstallation DevelopmentWith)
open Reconstruction.Whole (Plan Contract Installation Covered InstallReader)
variable {t : Surface.Target} {s : Scope} {w v : World} {d : Surface.Decl} {pub : Publication}

/-- Headers, promises and all-size definitions need no assumed reading
of their operands. The factory step with separate child premises is
outside this direct declaration rule. -/
theorem of_rule (f : Extension w v) (h : Declaration t w.frame s d pub v.frame) :
    Ready t f s d pub :=
  Proofs.ready f h

variable (a : Standard.Prepared t)

abbrev combined : Contract := Contract.union (Source.Whole.contract t a.types) (contract t)
abbrev law : Contract.Law (combined a) :=
  Contract.Law.union (Source.Whole.Matches t a.types) (Matches t)

theorem authorized (f : Extension w v) (hr : w.rules = some (policy a))
    (h : Reconstruction.Authorized w v s d pub) (mark : site d pub) :
    ∃ x : Installation (combined a) f s d pub, law a x := by
  rcases Proofs.authorized a f hr h mark with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨x.left, x.left_matches hx⟩
  · exact ⟨x.right, x.right_matches hx⟩

/-- Compose with other installation readers using the common union. -/
def install : InstallReader (law a) (some (policy a)) :=
  fun {_ _ d p} hr i => if ok : site d p then some ⟨authorized a i.extension hr i.justified ok⟩ else none

theorem install_iff (hr : w.rules = some (policy a)) (i : CheckedInstallation w s d pub) :
    (install a hr i).isSome ↔ site d pub := by unfold install; split <;> simp_all

/-- Job membership supplies the actual preceding interpretation and
the suffix that preserves its new symbols. -/
theorem linked {fs} (b : DevelopmentWith (policy a) a.types fs) (job : Job.install s d pub ∈ b.files.jobs)
    (mark : site d pub) :
    ∃ (w : World) (i : CheckedInstallation w s d pub) (_ : Extension i.world b.world)
      (x : Installation (combined a) i.extension s d pub), law a x := by
  obtain ⟨prior, i, tail, _⟩ := b.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  exact ⟨prior, i, tail, authorized a i.extension hr i.justified mark⟩

end Silmaril.Logic.Lem.Numeric.Class.Whole
