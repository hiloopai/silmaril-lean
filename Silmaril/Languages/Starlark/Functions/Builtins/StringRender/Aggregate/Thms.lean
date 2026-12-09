module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringRender.Aggregate

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

theorem aggregateRuns_iff (heap : Heap) (kind : StringRender) (fuel : Nat) (tasks : List RenderTask)
    (reversed : List FormatPiece) (out : Except Error (List FormatPiece)) :
    AggregateRuns heap kind fuel tasks reversed out ↔ scanAggregate heap kind fuel tasks reversed = out :=
  Proofs.Languages.Starlark.Functions.Builtins.aggregateRuns_iff heap kind fuel tasks reversed out

/-- A live set contributes exactly its stored representatives, in order, to the
ordinary quoted member traversal. The freeze flag does not affect the plan. -/
theorem setRuns_iff {heap : Heap} {kind : StringRender} {fuel depth : Nat} {active : List RenderAncestor}
    {address : Address} {members : List Lists.Value} {frozen : Bool} {rest : List RenderTask}
    {reversed : List FormatPiece} {out : Except Error (List FormatPiece)}
    (live : heap[address]? = some ⟨.set members, frozen⟩) :
    AggregateRuns heap kind (fuel + 1) (.visit (depth + 1) active (.set address) :: rest) reversed out ↔
      AggregateRuns heap kind fuel (.fields depth active members true :: .emit (.bytes #[93, 41]) :: rest)
        (.bytes #[115, 101, 116, 40, 91] :: reversed) out :=
  Proofs.Languages.Starlark.Functions.Builtins.setRuns_iff live

theorem heapStringRenders_iff (heap : Heap) (kind : StringRender) (value : Lists.Value) (out : Except Error Lists.Value) :
    HeapStringRenders heap kind value out ↔ stringRenderIn heap kind value = out :=
  Proofs.Languages.Starlark.Functions.Builtins.heapStringRenders_iff heap kind value out

/-- Aggregate rendering reads, but does not modify, the reached argument state. -/
theorem stringRenderInAt_eq_of_renders {kind : StringRender} {value : Lists.Value} {out : Except Error Lists.Value}
    (state : State) (ran : HeapStringRenders state.heap kind value out) :
    stringRenderInAt kind value state = fromExcept out state := by
  rw [stringRenderInAt, (heapStringRenders_iff ..).mp ran]

end Silmaril.Languages.Starlark.Functions.Builtins
