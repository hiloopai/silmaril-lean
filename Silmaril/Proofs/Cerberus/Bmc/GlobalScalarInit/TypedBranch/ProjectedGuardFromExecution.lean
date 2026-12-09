module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf.Semantics

theorem guardLookupProof {e : Execution} (ok : checkExecution e = true) (i : Event) :
    Nonempty (EventGuardBinding e i) := by
  simp only [checkExecution, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨_, _, _, inventory, allSources, _⟩ := ok
  have present : i.val ∈ e.sources.map Source.aid := by
    apply (List.isPerm_iff.mp inventory).mem_iff.mpr
    exact List.mem_range.mpr i.isLt
  obtain ⟨s, hs, eqId⟩ := List.mem_map.mp present
  have existsSource : (e.source i.val).isSome := by
    exact List.find?_isSome.mpr ⟨s, hs, by simp [eqId]⟩
  cases atRow : e.source i.val with
  | none => simp [atRow] at existsSource
  | some src =>
    have mem : src ∈ e.sources := List.mem_of_find?_eq_some atRow
    have id : src.aid = i.val := by
      have found := List.find?_some atRow
      simpa using found
    have chk := List.all_eq_true.mp allSources src mem
    simp only [sourceCheck, Bool.and_eq_true, and_assoc] at chk
    have eventTerm : ExactRf.matchesTree e.ast 39 src.event (ev i) = true := by
      simpa [id, CatSource.ev, ev, matchesAst, ExactRf.ctor, ExactRf.app, ExactRf.matchesTree]
        using chk.1
    exact ⟨⟨src,atRow,eventTerm,chk.2.1⟩⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
