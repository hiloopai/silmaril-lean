module

public import Silmaril.Cerberus.Bmc.Preexec.Defs

/-! The list-filtering stage of the pinned Cerberus `mk_preexec`, after action,
order-candidate and dependency-candidate collection. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Preexec

abbrev ThreadId := Nat

structure DependencyCandidates where
  addr : Edges
  data : Edges
  ctrl : Edges

/-- Inputs to the filtering stage. For correspondence to `mk_preexec`, IDs in `actions`
are unique, all candidate endpoints refer to these actions, and `threadOf` and `parent`
agree with the upstream action map and direct-parent map on the relevant keys.
`order` is the supplied `prod` list, not all pairs or a transitive closure. -/
structure SourceInput (σ : Type) where
  actions : List (Action σ)
  initialThread : ThreadId
  threadOf : ActionId → ThreadId
  parent : ThreadId → Option ThreadId
  order : Edges
  deps : DependencyCandidates

variable {σ : Type}

/-- Partition actions by initial thread, restrict order candidates by thread or direct
parenthood, and retain only dependency candidates present in `po`. Neither guards nor
the initial partition are used to filter edges in this stage. -/
def SourceInput.build (s : SourceInput σ) : Preexecution σ :=
  let initial := fun a : Action σ => s.threadOf a.id == s.initialThread
  let po := s.order.filter fun (a, b) => s.threadOf a == s.threadOf b
  let asw := s.order.filter fun (a, b) =>
    s.parent (s.threadOf a) == some (s.threadOf b) ||
      s.parent (s.threadOf b) == some (s.threadOf a)
  { initialActions := s.actions.filter initial
    actions := s.actions.filter fun a => !(initial a)
    po := po
    asw := asw
    addr := s.deps.addr.filter po.contains
    data := s.deps.data.filter po.contains
    ctrl := s.deps.ctrl.filter po.contains }

end Silmaril.Cerberus.Bmc.Preexec
