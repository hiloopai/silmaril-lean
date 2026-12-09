module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Runtime

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

/-- The optional operand is projected in the reached heap, before member work. -/
theorem projects_iff (heap : Heap) (operand : Option Value) (out : Except Error (List Value)) :
    Projects heap operand out ↔ project heap operand = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Runtime.projects_iff heap operand out

/-- Success appends exactly one fresh set cell; all errors preserve the
entire reached state and publish no partial result. -/
theorem allocates_iff (state : State) (operand : Option Value) (out : Outcome Value) :
    Allocates state operand out ↔ allocate operand state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Runtime.allocates_iff state operand out

theorem fromPrepared_iff (prepared : Outcome (Option Value)) (out : Outcome Value) :
    FromPrepared prepared out ↔ Outcome.resume prepared allocate = out := by
  cases prepared with
  | error => exact ⟨fun ran => by cases ran; rfl, fun eq => eq ▸ .failed⟩
  | ok => exact ⟨fun ran => by cases ran with | ready ran => exact (allocates_iff ..).mp ran,
      fun eq => .ready ((allocates_iff ..).mpr eq)⟩

theorem observes_iff (heap : Heap) (address : Address) (out : Except Error (List Value × Bool)) :
    Observes heap address out ↔ readCell heap address = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Runtime.observes_iff heap address out

theorem membersAt_eq_of_observes {state : State} {address : Address} {out : Except Error (List Value × Bool)}
    (ran : Observes state.heap address out) : membersAt address state = fromExcept (out.map Prod.fst) state := by
  simp only [membersAt, (observes_iff ..).mp ran]

theorem guards_iff (state : State) (address : Address) (out : Outcome Unit) :
    Guards state address out ↔ guardMutable address state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Runtime.guards_iff state address out

/-- Compose a guarded receiver edit with an independently specified plan. -/
theorem editsMembers_iff (state : State) (address : Address)
    (plan : List Value → Except Error (Option (List Value)))
    (plans : List Value → Except Error (Option (List Value)) → Prop)
    (agree : ∀ members result, plans members result ↔ plan members = result) (out : Outcome Value) :
    EditsMembers state address plans out ↔ editMembers address plan state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Runtime.editsMembers_iff state address plan plans agree out

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime
