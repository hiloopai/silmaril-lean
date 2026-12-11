module

public import Silmaril.Logic.Lem.Elaboration.Opaque.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Opaque

/-! # Carrier agreement and printer obligations after linking -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Opaque
open Core

variable {c : Client} {t : Surface.Target} {I : TypeModel} {prior ss} (d : Linked c t I prior ss)

theorem Linked.meaning : d.source.development.world.types.interpret c.head = c.meaning := by
  rw [d.source.development.files.extension.types_eq]
  exact (d.prepared.agrees c.head (List.mem_cons_self ..)).trans (I.bind_self ..)

theorem Linked.retained : Datatype.Agrees prior d.source.development.world.types I :=
  Proofs.retained d

/-- Invert an arbitrary installed type printer. Its only publication is
metadata attached to the declared subject. No term or type is replaced. -/
theorem Linked.printer {s span dst id ps rhs pub}
    (job : Job.install s ⟨span, .directive (.typeRep dst id ps rhs)⟩ pub ∈ d.source.development.files.jobs) :
    pub = c.site ∧ Printer c t s (.directive (.typeRep dst id ps rhs)) :=
  Proofs.printer d job

end Silmaril.Logic.Lem.Elaboration.Opaque
