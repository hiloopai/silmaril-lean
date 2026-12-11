module

public import Silmaril.Logic.Lem.Directives.Readback.Check

public section
namespace Silmaril.Logic.Lem.Directives.Readback.Proofs
open Elaboration
variable {t : Surface.Target} {reg w fs} {b : Build t reg w fs}

theorem mem (s : Site b) : s ∈ Readback.selected b := by
  rcases s with ⟨sc, d, p, job, e⟩
  apply List.mem_filterMap.mpr
  refine ⟨⟨.install sc d p, job⟩, List.mem_attach _ _, ?_⟩
  simp only [dite_eq_left e]

theorem source (b : Build t reg w fs) {path node} (src : InSources fs path node)
    (on : native? node = some t) :
    ∃ s ∈ Readback.selected b, s.scope.path = path ∧ s.decl.val = node := by
  have h : active t node ∧ requiresAdapter node := by
    unfold native? at on
    split at on <;> try contradiction
    all_goals split at on <;> try contradiction
    all_goals cases Option.some.inj on
    all_goals simp [active, directiveTargets, Elaboration.selected, requiresAdapter]; cases t <;> rfl
  obtain ⟨s, l, p, eq, _, job⟩ := b.adaptedJob src h.1 h.2
  let site : Site b := ⟨s, ⟨l, node⟩, p, job, on⟩
  exact ⟨site, mem site, eq, rfl⟩

end Silmaril.Logic.Lem.Directives.Readback.Proofs
