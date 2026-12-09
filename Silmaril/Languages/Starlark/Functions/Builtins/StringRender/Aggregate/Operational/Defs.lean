module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

abbrev RenderNext := Except Error (List RenderTask × Option FormatPiece)

/-- One independent observation of the ordered render plan. A suspended sibling
retains its parent's ancestors. List elements and dictionary values extend
that path; dictionary keys, tuple elements and set members retain it. -/
inductive RenderSteps (heap : Heap) (kind : StringRender) : RenderTask → List RenderTask → RenderNext → Prop where
  | emit {piece rest} : RenderSteps heap kind (.emit piece) rest (.ok (rest, some piece))
  | endFields {depth active first rest} :
      RenderSteps heap kind (.fields depth active [] first) rest (.ok (rest, none))
  | first {depth active value values rest} :
      RenderSteps heap kind (.fields depth active (value :: values) true) rest
        (.ok (.visit depth active value :: .fields depth active values false :: rest, none))
  | next {depth active value values rest} :
      RenderSteps heap kind (.fields depth active (value :: values) false) rest
        (.ok (.visit depth active value :: .fields depth active values false :: rest, some (.bytes #[44, 32])))
  | endEntries {depth active address first rest} :
      RenderSteps heap kind (.entries depth active address [] first) rest (.ok (rest, none))
  | firstEntry {depth active address entry entries rest} :
      RenderSteps heap kind (.entries depth active address (entry :: entries) true) rest
        (.ok (.visit depth active entry.key :: .emit (.bytes #[58, 32]) ::
          .visit depth (.dict address :: active) entry.value ::
          .entries depth active address entries false :: rest, none))
  | nextEntry {depth active address entry entries rest} :
      RenderSteps heap kind (.entries depth active address (entry :: entries) false) rest
        (.ok (.visit depth active entry.key :: .emit (.bytes #[58, 32]) ::
          .visit depth (.dict address :: active) entry.value ::
          .entries depth active address entries false :: rest, some (.bytes #[44, 32])))
  | dictCycle {depth active address rest} : .dict address ∈ active →
      RenderSteps heap kind (.visit depth active (.dict address)) rest (.error (.renderDictCycle address))
  | dictDepth {active address rest} : .dict address ∉ active →
      RenderSteps heap kind (.visit 0 active (.dict address)) rest (.error .renderDepthLimit)
  | dictMissing {depth active address rest} : .dict address ∉ active → heap[address]? = none →
      RenderSteps heap kind (.visit (depth + 1) active (.dict address)) rest (.error (.danglingAddress address))
  | dictKind {depth active address rest cell} : .dict address ∉ active → heap[address]? = some cell →
      (∀ entries, cell.contents ≠ .dict entries) →
      RenderSteps heap kind (.visit (depth + 1) active (.dict address)) rest (.error (.wrongCellKind address))
  | dict {depth active address rest entries frozen} : .dict address ∉ active →
      heap[address]? = some ⟨.dict entries, frozen⟩ →
      RenderSteps heap kind (.visit (depth + 1) active (.dict address)) rest
        (.ok (.entries depth active address entries true :: .emit (.byte 125) :: rest, some (.byte 123)))
  | cycle {depth active address rest} : .list address ∈ active →
      RenderSteps heap kind (.visit depth active (.list address)) rest (.error (.renderListCycle address))
  | listDepth {active address rest} : .list address ∉ active →
      RenderSteps heap kind (.visit 0 active (.list address)) rest (.error .renderDepthLimit)
  | listMissing {depth active address rest} : .list address ∉ active → heap[address]? = none →
      RenderSteps heap kind (.visit (depth + 1) active (.list address)) rest (.error (.danglingAddress address))
  | listKind {depth active address rest cell} : .list address ∉ active → heap[address]? = some cell →
      (∀ values, cell.contents ≠ .list values) →
      RenderSteps heap kind (.visit (depth + 1) active (.list address)) rest (.error (.wrongCellKind address))
  | list {depth active address rest values frozen} : .list address ∉ active →
      heap[address]? = some ⟨.list values, frozen⟩ →
      RenderSteps heap kind (.visit (depth + 1) active (.list address)) rest
        (.ok (.fields depth (.list address :: active) values true :: .emit (.byte 93) :: rest, some (.byte 91)))
  | tupleDepth {active address rest} :
      RenderSteps heap kind (.visit 0 active (.tuple address)) rest (.error .renderDepthLimit)
  | tupleMissing {depth active address rest} : heap[address]? = none →
      RenderSteps heap kind (.visit (depth + 1) active (.tuple address)) rest (.error (.danglingAddress address))
  | tupleKind {depth active address rest cell} : heap[address]? = some cell →
      (∀ values key, cell.contents ≠ .tuple values key) →
      RenderSteps heap kind (.visit (depth + 1) active (.tuple address)) rest (.error (.wrongCellKind address))
  | singleton {depth active address rest value key frozen} :
      heap[address]? = some ⟨.tuple [value] key, frozen⟩ →
      RenderSteps heap kind (.visit (depth + 1) active (.tuple address)) rest
        (.ok (.fields depth active [value] true :: .emit (.bytes #[44, 41]) :: rest, some (.byte 40)))
  | tuple {depth active address rest values key frozen} : (∀ value, values ≠ [value]) →
      heap[address]? = some ⟨.tuple values key, frozen⟩ →
      RenderSteps heap kind (.visit (depth + 1) active (.tuple address)) rest
        (.ok (.fields depth active values true :: .emit (.byte 41) :: rest, some (.byte 40)))
  | setDepth {active address rest} :
      RenderSteps heap kind (.visit 0 active (.set address)) rest (.error .renderDepthLimit)
  | setMissing {depth active address rest} : heap[address]? = none →
      RenderSteps heap kind (.visit (depth + 1) active (.set address)) rest (.error (.danglingAddress address))
  | setKind {depth active address rest cell} : heap[address]? = some cell →
      (∀ members, cell.contents ≠ .set members) →
      RenderSteps heap kind (.visit (depth + 1) active (.set address)) rest (.error (.wrongCellKind address))
  | setMembers {depth active address rest members frozen} : heap[address]? = some ⟨.set members, frozen⟩ →
      RenderSteps heap kind (.visit (depth + 1) active (.set address)) rest
        (.ok (.fields depth active members true :: .emit (.bytes #[93, 41]) :: rest,
          some (.bytes #[115, 101, 116, 40, 91])))
  | objectMissing {depth active address rest error} : heap.objectData address = .error error →
      RenderSteps heap kind (.visit depth active (.moduleObj address)) rest (.error error)
  | moduleName {depth active address rest name members} : heap.objectData address = .ok (.module name, members) →
      RenderSteps heap kind (.visit depth active (.moduleObj address)) rest
        (.ok (.emit (.quoted name) :: .emit (.byte 62) :: rest, some (.bytes "<module ".toUTF8.data)))
  | hostLabel {depth active address rest host members} : heap.objectData address = .ok (.host host, members) →
      RenderSteps heap kind (.visit depth active (.moduleObj address)) rest
        (.ok (rest, some (.bytes host.name.toUTF8.data)))
  | byteOrdinals {depth active bytes rest} :
      RenderSteps heap kind (.visit depth active (.stringElemOrds bytes)) rest
        (.ok (.emit (.bytes ".elem_ords()".toUTF8.data) :: rest, some (.quoted bytes)))
  | codepoints {depth active ordinal bytes rest} :
      RenderSteps heap kind (.visit depth active (.stringCodepoints ordinal bytes)) rest
        (.ok (.emit (.bytes (codepointSuffix ordinal)) :: rest, some (.quoted bytes)))
  | leaf {depth active value rest piece} : usesRenderPlan value = false →
      RendersFormat true value (.ok piece) →
      RenderSteps heap kind (.visit depth active value) rest (.ok (rest, some piece))
  | excluded {depth active value rest error} : usesRenderPlan value = false →
      RendersFormat true value (.error error) →
      RenderSteps heap kind (.visit depth active value) rest (.error (.builtinType (.stringRender kind) value))

inductive AggregateRuns (heap : Heap) (kind : StringRender) :
    Nat → List RenderTask → List FormatPiece → Except Error (List FormatPiece) → Prop where
  | done {fuel reversed} : AggregateRuns heap kind fuel [] reversed (.ok reversed.reverse)
  | exhausted {task rest reversed} : AggregateRuns heap kind 0 (task :: rest) reversed (.error .renderWorkLimit)
  | fault {fuel task rest reversed error} : RenderSteps heap kind task rest (.error error) →
      AggregateRuns heap kind (fuel + 1) (task :: rest) reversed (.error error)
  | more {fuel task rest reversed tasks piece out} : RenderSteps heap kind task rest (.ok (tasks, piece)) →
      AggregateRuns heap kind fuel tasks (piece.toList ++ reversed) out →
      AggregateRuns heap kind (fuel + 1) (task :: rest) reversed out

/-- The byte bound is checked only after planning has no further reachable fault. -/
inductive AggregatePacks (pieces : List FormatPiece) : Except Error Lists.Value → Prop where
  | work : aggregateRenderWork < (pieces.map quoteInputSize).sum →
      AggregatePacks pieces (.error .renderWorkLimit)
  | fit : (pieces.map quoteInputSize).sum ≤ aggregateRenderWork →
      (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit →
      AggregatePacks pieces (.ok (Lists.Value.ofStringBytes (pieces.flatMap FormatPiece.contents).toArray))
  | oversized : (pieces.map quoteInputSize).sum ≤ aggregateRenderWork →
      sequenceSizeLimit < (pieces.flatMap FormatPiece.contents).length →
      AggregatePacks pieces (.error (.sequenceSizeLimit (pieces.flatMap FormatPiece.contents).length))

inductive HeapStringRenders (heap : Heap) (kind : StringRender) : Lists.Value → Except Error Lists.Value → Prop where
  | base {value out} : usesRenderPlan value = false → StringRenders kind value out →
      HeapStringRenders heap kind value out
  | fault {value error} : usesRenderPlan value = true →
      AggregateRuns heap kind aggregateRenderWork [.visit aggregateRenderDepth [] value] [] (.error error) →
      HeapStringRenders heap kind value (.error error)
  | packed {value pieces out} : usesRenderPlan value = true →
      AggregateRuns heap kind aggregateRenderWork [.visit aggregateRenderDepth [] value] [] (.ok pieces) →
      AggregatePacks pieces out → HeapStringRenders heap kind value out

end Silmaril.Languages.Starlark.Functions.Builtins
