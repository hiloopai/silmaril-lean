module

public import Silmaril.Machine.SQLite.Spec.Shell.Defs

@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Shell

variable {Sql Cmd E : Type} (view : E → Option (Observation Sql Cmd))

theorem project_append (a b : List E) :
    project view (a ++ b) = project view a ++ project view b :=
  List.filterMap_append

theorem project_prefix {a b : List E} (h : a <+: b) :
    project view a <+: project view b := by
  obtain ⟨tail, rfl⟩ := h
  exact ⟨_, (project_append view a tail).symm⟩

theorem projectSet_mono {a b : Set (List E)} (h : a ⊆ b) :
    projectSet view a ⊆ projectSet view b :=
  fun _ ⟨log, ha, eq⟩ => ⟨log, h ha, eq⟩

/-- Safety on a projected language quantifies over *all* its concrete witnesses. -/
theorem projectSet_subset_iff (logs : Set (List E)) (safe : TraceSet Sql Cmd) :
    projectSet view logs ⊆ safe ↔ ∀ l ∈ logs, project view l ∈ safe :=
  ⟨fun h l hl => h ⟨l, hl, rfl⟩, fun h _ ⟨l, hl, eq⟩ => eq ▸ h l hl⟩

namespace Trace

variable {Sql Cmd : Type}

theorem process_append (a b : Trace Sql Cmd) :
    (a ++ b).process = a.process ++ b.process :=
  List.filterMap_append

end Trace

namespace TraceSet

variable {Sql Cmd : Type}

theorem prefixClosed_univ : PrefixClosed (Set.univ : TraceSet Sql Cmd) := by
  intro _ _ _
  trivial

theorem prefixClosed_inter {L M : TraceSet Sql Cmd}
    (hL : PrefixClosed L) (hM : PrefixClosed M) : PrefixClosed (L ∩ M) := by
  intro _ _ h
  exact ⟨hL h.1, hM h.2⟩

theorem progress_of_assumption {fair : Prop} {L : TraceSet Sql Cmd}
    {enabled done : Trace Sql Cmd → Prop} (h : ProgressUnder fair L enabled done)
    (hf : fair) : Progress L enabled done :=
  h hf

/-- Finite trace sets do not by themselves guarantee progress to a nonempty trace. -/
theorem not_every_traceSet_progress :
    ¬ (∀ L : TraceSet Sql Cmd, Progress L (fun _ => True) (fun t => t ≠ [])) := by
  intro h
  have hmem : ([] : Trace Sql Cmd) ∈ ({[]} : TraceSet Sql Cmd) := rfl
  rcases h ({[]} : TraceSet Sql Cmd) hmem trivial with ⟨u, hu, hne⟩
  exact hne hu

end TraceSet

end Silmaril.Machine.SQLite.Spec.Shell
