module

public import Silmaril.Languages.Starlark.Functions.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.CallableRender

open Lists

/-- The receiver type belongs to the bound method representation. No receiver
is evaluated, and no variable, attribute expression, or call-site is consulted. -/
def methodType : Builtin → Option String
  | .listAppend _ | .listExtend _ | .listClear _ | .listPop _ | .listInsert _ | .listRemove _
  | .listIndex _ => some "list"
  | .dictGet _ | .dictPop _ | .dictSetDefault _ | .dictClear _ | .dictPopItem _ | .dictSnapshot _ _
  | .dictUpdate _ => some "dict"
  | .setAdd _ | .setDiscard _ | .setRemove _ | .setClear _ | .setPop _ | .setUnion _ | .setIntersection _
  | .setDifference _ | .setSymmetricDifference _ | .setSuperset _ | .setSubset _ | .setUpdate _ => some "set"
  | .bytesElems _ => some "bytes"
  | .stringAffix _ _ | .stringRemoveAffix _ _ | .stringSearch _ _ | .boundSearch .. | .stringPartition _ _
  | .stringReplace _ | .stringJoin _ | .stringFormat _ | .stringIsSpace _ | .stringCharacter _ _
  | .stringCase _ _ | .stringCaseConversion _ _ | .stringSplit _ _ | .stringSplitLines _
  | .stringStrip _ _ | .stringElems _ | .stringElemOrds _ | .stringCodepoints _ _ => some "string"
  | _ => none

/-- Bound per-leaf name bytes before assembling a label. The aggregate planner
also bounds depth, work, and total output independently. -/
def label (program : Program) (heap : Heap) (kind : StringRender) :
    Lists.Value → Option (Except Error FormatPiece)
  | value@(.function address) => some do
    let closure ← match heap[address]? with
      | some ⟨.function closure, _⟩ => .ok closure
      | some _ => .error (.wrongCellKind address)
      | none => .error (.danglingAddress address)
    let some declaration := program[closure.declaration]? | throw (.unknownDeclaration closure.declaration)
    let some name := declaration.callableSourceName |
      throw (.builtinType (.stringRender kind) value)
    if name.utf8ByteSize > 128 then throw .renderWorkLimit
    return .bytes ("<function " ++ name ++ ">").toUTF8.data
  | .builtin id => some <| .ok <| .bytes <| (match methodType id with
      | some receiver => "<built-in method " ++ id.name ++ " of " ++ receiver ++ " value>"
      | none => "<built-in function " ++ id.name ++ ">").toUTF8.data
  | _ => none

def step (program : Program) (heap : Heap) (kind : StringRender)
    (task : RenderTask) (rest : List RenderTask) : Except Error (List RenderTask × Option FormatPiece) :=
  match task with
  | .visit _ _ value => match label program heap kind value with
    | some rendered => rendered.map fun piece => (rest, some piece)
    | none => renderTask heap kind task rest
  | _ => renderTask heap kind task rest

/-- Use the original conversions for non-aggregate, non-callable values,
including direct binary `str`/`repr`. Inside aggregates only callable leaves
change; delimiters, original keys, order, byte handling and faults are shared. -/
def render (program : Program) (heap : Heap) (kind : StringRender) (value : Lists.Value) : Except Error Lists.Value :=
  let callable := match value with
    | .function _ | .builtin _ => true
    | _ => false
  if isRenderAggregate value || callable then
    (scanRenderTasks (step program heap kind) aggregateRenderWork
      [.visit aggregateRenderDepth [] value] []).bind packAggregate
  else stringRenderCallIn heap kind value

/-- Program-aware dispatch adds just the opted-in one-expanded-positional
case. All argument refusals and other builtin calls keep the old path. -/
def selected (state : State) (id : Builtin) (actual : Actual) : Option (StringRender × Lists.Value) :=
  match id, actual.keywords, actual.positional with
  | .stringRender kind, [], [value] => if state.callableRender then some (kind, value) else none
  | _, _, _ => none

def invoke (program : Program) (id : Builtin) (actual : Actual) : Meaning Lists.Value := fun state =>
  match selected state id actual with
  | some (kind, value) => fromExcept (render program state.heap kind value) state
  | none => Builtins.invoke id actual state

end Silmaril.Languages.Starlark.Functions.Builtins.CallableRender
