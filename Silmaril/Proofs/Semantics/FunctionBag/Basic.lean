module

public import Silmaril.Semantics.FunctionBag.Defs
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Semantics.FunctionBag.Proofs

variable {ABI Effect Place : Type} {s t : Shape ABI Effect} {policy : LinkPolicy ABI Effect Place}

theorem flatten_valid [DecidableEq ABI] [DecidableEq Effect] (w : LinkWitness s policy)
    (valid : s.Valid) : w.flatten.Valid := by
  obtain ⟨members, imports, exports, wires, validImport, validExport⟩ := valid
  refine ⟨members, (List.filter_sublist.map _).nodup imports,
    (List.filter_sublist.map _).nodup exports, ?_, ?_, ?_⟩
  · intro edge listed
    rcases List.mem_append.mp listed with old | new
    · exact wires edge old
    · obtain ⟨binding, bindingMember, rfl⟩ := List.mem_map.mp new
      have compatible := w.checked.2 binding bindingMember
      exact ⟨(validImport _ compatible.1).1, (validExport _ compatible.2.1).1⟩
  · intro port listed
    exact validImport port (List.mem_of_mem_filter listed)
  · intro port listed
    exact validExport port (List.mem_of_mem_filter listed)

theorem remaining_iff (w : LinkWitness s policy) (i : Import ABI Effect) :
    i ∈ w.remaining ↔ i ∈ s.imports ∧ w.resolve i.cut.name = none := by
  simp [LinkWitness.remaining, Option.isNone_iff_eq_none]

theorem dispatch_allowed [DecidableEq ABI] [DecidableEq Effect] (w : LinkWitness s policy)
    (valid : s.Valid) {caller : FunctionId} {move : Transfer} (allowed : s.Allows caller move) :
    w.flatten.Allows caller (w.dispatch move) := by
  cases move with
  | returned => exact allowed
  | internal site target => exact List.mem_append_left _ allowed
  | openPort name =>
    obtain ⟨port, listed, nameEq, origin⟩ := allowed
    cases chosen : w.resolve name with
    | none =>
      rw [LinkWitness.dispatch, chosen]
      exact ⟨port, (remaining_iff w port).mpr ⟨listed, nameEq ▸ chosen⟩, nameEq, origin⟩
    | some binding =>
      have bound := List.mem_of_find?_eq_some chosen
      have compatible := w.checked.2 binding bound
      have chosenName : binding.required.cut.name = name := by
        simpa using List.find?_some chosen
      have same := List.inj_on_of_nodup_map valid.2.1 compatible.1 listed
        (chosenName.trans nameEq.symm)
      rw [LinkWitness.dispatch, chosen]
      have callerEq : binding.wire.caller = caller := by
        simpa only [Binding.wire, same] using origin
      rw [← callerEq]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨binding, bound, rfl⟩)

theorem allows_rename (m : Matching s t) {f : FunctionId} {move : Transfer}
    (allowed : s.Allows f move) : t.Allows (m.rename.function f) (m.rename.transfer move) := by
  cases move with
  | returned => exact m.members f allowed
  | internal site target => exact m.wires ⟨f, site, target⟩ allowed
  | openPort name =>
    obtain ⟨port, listed, nameEq, origin⟩ := allowed
    exact ⟨m.rename.importPort port, m.imports port listed,
      congrArg m.rename.importName nameEq, congrArg m.rename.function origin⟩

theorem lift {Src Dst : Type} (m : Matching s t) {source : Step Src Effect}
    {target : Step Dst Effect} {reachable : FunctionId → Src → Prop} {related : Src → Dst → Prop}
    (valid : Validation m source target reachable related) {f before trace port after}
    (run : Run source f before trace port after) (initial : reachable f before)
    {other : Dst} (relatedEntry : related before other) :
    ∃ finish, Run (Step.Within t target) (m.rename.function f) other trace
        (port.map m.rename.importName) finish ∧
      related after finish ∧ m.Boundary port ∧ ∀ e ∈ trace, e ∈ s.effects ∧ e ∈ t.effects := by
  induction run generalizing other with
  | returned localStep =>
    obtain ⟨allowed, bound⟩ := valid.covered initial localStep
    obtain ⟨finish, step, relatedFinish⟩ := valid.pointwise initial relatedEntry localStep
    exact ⟨finish, .returned ⟨step, allows_rename m allowed⟩, relatedFinish, trivial,
      fun e listed => ⟨bound e listed, m.effects e (bound e listed)⟩⟩
  | openPort localStep =>
    obtain ⟨allowed, bound⟩ := valid.covered initial localStep
    obtain ⟨finish, step, relatedFinish⟩ := valid.pointwise initial relatedEntry localStep
    have allowedTarget := allows_rename m allowed
    obtain ⟨i, listed, nameEq, _⟩ := allowed
    exact ⟨finish, .openPort ⟨step, allowedTarget⟩, relatedFinish,
      ⟨i, listed, nameEq, m.imports i listed⟩,
      fun e listed => ⟨bound e listed, m.effects e (bound e listed)⟩⟩
  | internal localStep _ ih =>
    obtain ⟨allowed, bound⟩ := valid.covered initial localStep
    obtain ⟨middle, step, relatedMiddle⟩ := valid.pointwise initial relatedEntry localStep
    obtain ⟨finish, tail, relatedFinish, boundary, restBound⟩ :=
      ih (valid.handoff initial localStep) relatedMiddle
    refine ⟨finish, .internal ⟨step, allows_rename m allowed⟩ tail, relatedFinish, boundary, ?_⟩
    intro e listed
    exact (List.mem_append.mp listed).elim
      (fun h => ⟨bound e h, m.effects e (bound e h)⟩) (restBound e)

end Silmaril.Semantics.FunctionBag.Proofs
