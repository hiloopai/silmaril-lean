module

public import Silmaril.Logic.Lem.Library.Structural.Adapter
public import Silmaril.Logic.Lem.Library.Structural.Logical
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Library.Structural.Description

/-! # Unique description after linking other components -/

public section
namespace Silmaril.Logic.Lem.Library.Structural.Description
open Elaboration

theorem Realized.after {w v : World} (f : Extension w v) (h : Realized w.frame) : Realized v.frame :=
  Proofs.after f h

/-- With the logical component first, only exclusion of a competing
installation at the same site is needed from the rest of the policy. -/
theorem installed {r : Rules} {D inputs s d}
    (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (direct : ∀ w v, ¬r.declaration w s d publication v)
    (step : ∀ w v cs, ¬r.declarationStep w s d publication v cs)
    (job : Job.install s d publication ∈ b.files.jobs) : Specifies s d.val ∧ Realized b.world.frame := by
  apply Proofs.installed b _ job
  rintro w v ((h | h) | ⟨cs, h | h⟩)
  exacts [h, (direct w v h).elim, h.elim, (step w v cs h).elim]

end Silmaril.Logic.Lem.Library.Structural.Description
