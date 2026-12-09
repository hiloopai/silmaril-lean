module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private def leafNext (kind : StringRender) (value : Value) (rest : List RenderTask) :
    Except Error FormatPiece → RenderNext
  | .ok piece => .ok (rest, some piece)
  | .error _ => .error (.builtinType (.stringRender kind) value)

private theorem leaf_eq {heap kind depth active value rest} (leaf : usesRenderPlan value = false) :
    renderTask heap kind (.visit depth active value) rest = leafNext kind value rest (renderFormat true value) := by
  cases value <;> first | rfl | cases leaf

private theorem step_eq {heap kind task rest out} (ran : RenderSteps heap kind task rest out) :
    renderTask heap kind task rest = out := by
  cases ran with
  | emit | endFields | first | next | endEntries | firstEntry | nextEntry | tupleDepth | setDepth | byteOrdinals | codepoints => rfl
  | cycle hit | dictCycle hit => simp [renderTask, hit]
  | listDepth miss | dictDepth miss => simp [renderTask, miss]
  | listMissing miss found | list miss found | dictMissing miss found | dict miss found =>
    simp [renderTask, miss, found]
  | dictKind miss found wrong =>
    rename_i cell
    rcases cell with ⟨contents, frozen⟩
    cases contents with
    | dict entries => exact (wrong entries rfl).elim
    | _ => simp [renderTask, miss, found]
  | listKind miss found wrong =>
    rename_i cell
    rcases cell with ⟨contents, frozen⟩
    cases contents with
    | list values => exact (wrong values rfl).elim
    | _ => simp [renderTask, miss, found]
  | tupleMissing found => simp [renderTask, Heap.tupleFields, found]
  | tupleKind found wrong =>
    rename_i cell
    rcases cell with ⟨contents, frozen⟩
    cases contents with
    | tuple values key => exact (wrong values key rfl).elim
    | _ => simp [renderTask, Heap.tupleFields, found]
  | singleton found => simp [renderTask, Heap.tupleFields, found, tupleEnd]
  | @tuple _ _ _ _ values _ _ nonSingleton found =>
    have close : tupleEnd values = .byte 41 := by
      cases values with
      | nil => rfl
      | cons value values =>
        cases values with
        | nil => exact (nonSingleton value rfl).elim
        | cons => rfl
    simp [renderTask, Heap.tupleFields, found, close]
  | setMissing found | setMembers found => simp [renderTask, found]
  | objectMissing found | moduleName found | hostLabel found => simp [renderTask, found, bind, Except.bind]
  | setKind found wrong =>
    rename_i cell
    rcases cell with ⟨contents, frozen⟩
    cases contents with
    | set members => exact (wrong members rfl).elim
    | _ => simp [renderTask, found]
  | leaf base read | excluded base read =>
    rw [leaf_eq base, (rendersFormat_iff ..).mp read]
    rfl

private theorem step_run (heap : Heap) (kind : StringRender) (task : RenderTask) (rest : List RenderTask) :
    RenderSteps heap kind task rest (renderTask heap kind task rest) := by
  suffices ∃ out, RenderSteps heap kind task rest out by
    obtain ⟨_, ran⟩ := this
    exact step_eq ran ▸ ran
  cases task with
  | emit => exact ⟨_, .emit⟩
  | fields depth active values first =>
    cases values with
    | nil => exact ⟨_, .endFields⟩
    | cons =>
      cases first
      · exact ⟨_, .next⟩
      · exact ⟨_, .first⟩
  | entries depth active address entries first =>
    cases entries with
    | nil => exact ⟨_, .endEntries⟩
    | cons =>
      cases first
      · exact ⟨_, .nextEntry⟩
      · exact ⟨_, .firstEntry⟩
  | visit depth active value =>
    have leaf (base : usesRenderPlan value = false) :
        ∃ out, RenderSteps heap kind (.visit depth active value) rest out := by
      cases read : renderFormat true value with
      | ok => exact ⟨_, .leaf base ((rendersFormat_iff ..).mpr read)⟩
      | error => exact ⟨_, .excluded base ((rendersFormat_iff ..).mpr read)⟩
    cases value with
    | dict address =>
      by_cases hit : RenderAncestor.dict address ∈ active
      · exact ⟨_, .dictCycle hit⟩
      cases depth with
      | zero => exact ⟨_, .dictDepth hit⟩
      | succ =>
        cases found : heap[address]? with
        | none => exact ⟨_, .dictMissing hit found⟩
        | some cell =>
          rcases cell with ⟨contents, frozen⟩
          cases contents with
          | dict => exact ⟨_, .dict hit found⟩
          | _ => exact ⟨_, .dictKind hit found (by simp)⟩
    | list address =>
      by_cases hit : RenderAncestor.list address ∈ active
      · exact ⟨_, .cycle hit⟩
      cases depth with
      | zero => exact ⟨_, .listDepth hit⟩
      | succ =>
        cases found : heap[address]? with
        | none => exact ⟨_, .listMissing hit found⟩
        | some cell =>
          rcases cell with ⟨contents, frozen⟩
          cases contents with
          | list => exact ⟨_, .list hit found⟩
          | _ => exact ⟨_, .listKind hit found (by simp)⟩
    | tuple address =>
      cases depth with
      | zero => exact ⟨_, .tupleDepth⟩
      | succ =>
        cases found : heap[address]? with
        | none => exact ⟨_, .tupleMissing found⟩
        | some cell =>
          rcases cell with ⟨contents, frozen⟩
          cases contents with
          | tuple values key =>
            cases values with
            | nil => exact ⟨_, .tuple (by simp) found⟩
            | cons value values =>
              cases values with
              | nil => exact ⟨_, .singleton found⟩
              | cons => exact ⟨_, .tuple (by simp) found⟩
          | _ => exact ⟨_, .tupleKind found (by simp)⟩
    | set address =>
      cases depth with
      | zero => exact ⟨_, .setDepth⟩
      | succ =>
        cases found : heap[address]? with
        | none => exact ⟨_, .setMissing found⟩
        | some cell =>
          rcases cell with ⟨contents, frozen⟩
          cases contents with
          | set => exact ⟨_, .setMembers found⟩
          | _ => exact ⟨_, .setKind found (by simp)⟩
    | moduleObj address =>
      cases found : heap.objectData address with
      | error => exact ⟨_, .objectMissing found⟩
      | ok pair =>
        obtain ⟨tag, members⟩ := pair
        cases tag with
        | module => exact ⟨_, .moduleName found⟩
        | host => exact ⟨_, .hostLabel found⟩
    | stringElemOrds => exact ⟨_, .byteOrdinals⟩
    | stringCodepoints => exact ⟨_, .codepoints⟩
    | _ => exact leaf rfl

theorem aggregateRuns_iff (heap : Heap) (kind : StringRender) (fuel : Nat) (tasks : List RenderTask)
    (reversed : List FormatPiece) (out : Except Error (List FormatPiece)) :
    AggregateRuns heap kind fuel tasks reversed out ↔ scanAggregate heap kind fuel tasks reversed = out := by
  constructor
  · intro ran
    induction ran with
    | done => simp [scanAggregate, scanRenderTasks]
    | exhausted => rfl
    | fault step => simp [scanAggregate, scanRenderTasks, step_eq step]
    | more step _ ih =>
      simp only [scanAggregate] at ih
      simp [scanAggregate, scanRenderTasks, step_eq step, ih]
  · intro eq
    induction fuel generalizing tasks reversed out with
    | zero =>
      cases tasks with
      | nil => exact eq ▸ .done
      | cons => exact eq ▸ .exhausted
    | succ fuel ih =>
      cases tasks with
      | nil => exact eq ▸ .done
      | cons task rest =>
        have step := step_run heap kind task rest
        cases read : renderTask heap kind task rest with
        | error error => exact (show .error error = out from by simpa [scanAggregate, scanRenderTasks, read] using eq) ▸ .fault (read ▸ step)
        | ok next =>
          rcases next with ⟨tasks, piece⟩
          exact .more (read ▸ step) (ih _ _ _ (by simpa [scanAggregate, scanRenderTasks, read] using eq))

private theorem byteCount (pieces : List FormatPiece) :
    (pieces.map FormatPiece.size).sum = (pieces.flatMap FormatPiece.contents).length := by
  induction pieces with
  | nil => rfl
  | cons piece rest ih => simp [formatPiece_size_eq_length piece, ← ih]

theorem setRuns_iff {heap : Heap} {kind : StringRender} {fuel depth : Nat} {active : List RenderAncestor}
    {address : Address} {members : List Value} {frozen : Bool} {rest : List RenderTask}
    {reversed : List FormatPiece} {out : Except Error (List FormatPiece)}
    (live : heap[address]? = some ⟨.set members, frozen⟩) :
    AggregateRuns heap kind (fuel + 1) (.visit (depth + 1) active (.set address) :: rest) reversed out ↔
      AggregateRuns heap kind fuel (.fields depth active members true :: .emit (.bytes #[93, 41]) :: rest)
        (.bytes #[115, 101, 116, 40, 91] :: reversed) out := by
  rw [aggregateRuns_iff, aggregateRuns_iff]
  have step := step_eq (RenderSteps.setMembers (kind := kind) (depth := depth) (active := active)
    (rest := rest) live)
  simp [scanAggregate, scanRenderTasks, step]

private theorem packs_iff (pieces : List FormatPiece) (out : Except Error Value) :
    AggregatePacks pieces out ↔ packAggregate pieces = out := by
  have fitsEq (work : (pieces.map quoteInputSize).sum ≤ aggregateRenderWork)
      (fits : (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit) :
      packAggregate pieces = .ok (Value.ofStringBytes (pieces.flatMap FormatPiece.contents).toArray) := by
    unfold packAggregate
    rw [ite_eq_right (Nat.not_lt.mpr work), byteCount]
    simp only [checkSequenceSize, ite_eq_left fits, bind, Except.bind, pure, Except.pure]
  have largeEq (work : (pieces.map quoteInputSize).sum ≤ aggregateRenderWork)
      (large : sequenceSizeLimit < (pieces.flatMap FormatPiece.contents).length) :
      packAggregate pieces = .error (.sequenceSizeLimit (pieces.flatMap FormatPiece.contents).length) := by
    unfold packAggregate
    rw [ite_eq_right (Nat.not_lt.mpr work), byteCount]
    simp only [checkSequenceSize, ite_eq_right (Nat.not_le.mpr large), bind, Except.bind]
  have workEq (over : aggregateRenderWork < (pieces.map quoteInputSize).sum) :
      packAggregate pieces = .error .renderWorkLimit := by simp only [packAggregate, ite_eq_left over]
  constructor
  · intro ran
    cases ran with
    | work over => exact workEq over
    | fit work fits => exact fitsEq work fits
    | oversized work large => exact largeEq work large
  · intro computed
    by_cases work : (pieces.map quoteInputSize).sum ≤ aggregateRenderWork
    · by_cases fits : (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit
      · exact ((fitsEq work fits).symm.trans computed) ▸ AggregatePacks.fit work fits
      · have large := Nat.lt_of_not_ge fits
        exact ((largeEq work large).symm.trans computed) ▸ AggregatePacks.oversized work large
    · have over := Nat.lt_of_not_ge work
      exact ((workEq over).symm.trans computed) ▸ AggregatePacks.work over

theorem heapStringRenders_iff (heap : Heap) (kind : StringRender) (value : Value) (out : Except Error Value) :
    HeapStringRenders heap kind value out ↔ stringRenderIn heap kind value = out := by
  constructor
  · intro ran
    cases ran with
    | base h ran => simp [stringRenderIn, h, (stringRenders_iff ..).mp ran]
    | fault h ran => simp [stringRenderIn, h, (aggregateRuns_iff ..).mp ran, Except.bind]
    | packed h ran packed => simp [stringRenderIn, h, (aggregateRuns_iff ..).mp ran, Except.bind, (packs_iff ..).mp packed]
  · intro computed
    cases shape : usesRenderPlan value with
    | false => exact .base shape ((stringRenders_iff ..).mpr (by simpa [stringRenderIn, shape] using computed))
    | true =>
      cases read : scanAggregate heap kind aggregateRenderWork [.visit aggregateRenderDepth [] value] [] with
      | error error =>
        have equal : .error error = out := by simpa [stringRenderIn, shape, read, Except.bind] using computed
        exact equal ▸ HeapStringRenders.fault shape ((aggregateRuns_iff ..).mpr read)
      | ok pieces =>
        exact .packed shape ((aggregateRuns_iff ..).mpr read)
          ((packs_iff ..).mpr (by simpa [stringRenderIn, shape, read, Except.bind] using computed))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
