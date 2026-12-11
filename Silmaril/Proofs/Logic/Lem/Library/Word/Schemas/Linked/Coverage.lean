module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Check

/-! # Exhaustion of the selected claims of both modules -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

theorem classify (x : Certificate d) (all : complete d) (q : Obligation (world d))
    (mem : q ∈ d.development.obligations) (owner : wordKey q.key) :
    Observations.selected q ∨ ∃ a, (x.matched d a).source.claim = q := by
  obtain ⟨keys, cover⟩ := Bool.and_eq_true_iff.mp all
  have sel := List.all_eq_true.mp cover q (List.mem_filter.mpr ⟨mem, owner⟩)
  rcases Bool.or_eq_true_iff.mp sel with closed | openClaim
  · exact .inl closed
  · obtain ⟨a, _, eq⟩ := List.any_eq_true.mp openClaim
    exact .inr ⟨a, sameClaim d (of_decide_eq_true keys) (x.matched d a).source mem (eq_of_beq eq)⟩

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
