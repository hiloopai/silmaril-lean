module

public import Silmaril.Logic.Lem.Elaboration.Opaque.Defs
import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Opaque.Proofs
open Core

variable {c : Client} {t : Surface.Target} {I : TypeModel} {prior ss} (d : Linked c t I prior ss)

theorem retained : Datatype.Agrees prior d.source.development.world.types I := by
  intro old mem
  have ne : c.head ≠ old := fun eq => d.fresh.2.2.2.2 old mem (congrArg key eq)
  rw [d.source.development.files.extension.types_eq]
  exact (d.prepared.agrees old (List.mem_cons_of_mem _ mem)).trans (I.bind_other ne _)

theorem printer {s span dst id ps rhs pub}
    (job : Job.install s ⟨span, .directive (.typeRep dst id ps rhs)⟩ pub ∈ d.source.development.files.jobs) :
    pub = c.site ∧ Printer c t s (.directive (.typeRep dst id ps rhs)) := by
  let b := d.source.development
  obtain ⟨w, i, e, _⟩ := b.installed job
  have hr : w.rules = some (policy c t d.prepared.plan) :=
    (i.extension.comp e).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨r, reg, law⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  rcases law with (h|h)|⟨_, h|h, _⟩
  · exact h.2.2
  · obtain ⟨_, _, ds, bad, _⟩ := h
    cases bad
  · exact h.elim
  · exact h.elim

end Silmaril.Logic.Lem.Elaboration.Opaque.Proofs
