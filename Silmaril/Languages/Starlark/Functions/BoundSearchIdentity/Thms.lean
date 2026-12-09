module

public import Silmaril.Languages.Starlark.Functions.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.BoundSearchIdentity

open Lists

/-- The opt-in allocates only after a successful supported lookup. The new
identity is the old heap size, disjoint from all preceding cell addresses. -/
theorem selected_fresh (state : State) (selector : Attribute) (text : String) (kind : StringSearch)
    (enabled : state.boundSearchIdentity = true)
    (found : selector.bind (.string text) = some (.stringSearch kind text)) :
    selector.select [.string text] state = .ok (.builtin (.boundSearch state.heap.size kind text))
      {state with heap := state.heap.push ⟨.boundSearch kind text, true⟩} := by
  change Attribute.finishSelection (.string text) state (selector.selectOne state.heap (.string text)) = _
  rw [Attribute.selectOne, show (Value.string text).moduleAddress? = none from rfl, found]
  simp [Attribute.finishSelection, Attribute.searchSelection, enabled]

/-- Later call preparation uses the cell's checked bound receiver, without
allocating another identity or changing the already-expanded arguments. -/
theorem prepares (program : Program) (available : List DeclarationId) (actual : Actual)
    (state : State) (address : Address) (kind : StringSearch) (text : String)
    (live : state.heap.checkBoundSearch address kind text = true) :
    prepareExpanded program available actual (.builtin (.boundSearch address kind text)) state =
      .ok (.builtin (.stringSearch kind text) actual) state := by
  change (if state.heap.checkBoundSearch address kind text then
    EStateM.Result.ok (CallPlan.builtin (available := available) (.stringSearch kind text) actual) state
    else EStateM.Result.error
      (if state.heap[address]?.isNone then Error.danglingAddress address else Error.wrongCellKind address) state) = _
  rw [live]
  rfl

end Silmaril.Languages.Starlark.Functions.BoundSearchIdentity
