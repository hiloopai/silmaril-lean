module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Go's cycle path distinguishes list and dictionary identities. Keeping the
kind also prevents a wrong-kind reference from being mistaken for a cycle. -/
inductive RenderAncestor where
  | list (address : Address)
  | dict (address : Address)
  deriving DecidableEq

/-- A continuation carries the active ancestors, not a global visited set.
Tuple and set descent do not extend that path. The final delimiter is its own task. -/
inductive RenderTask where
  | visit (depth : Nat) (active : List RenderAncestor) (value : Lists.Value)
  | fields (depth : Nat) (active : List RenderAncestor) (values : List Lists.Value) (first : Bool)
  | entries (depth : Nat) (active : List RenderAncestor) (address : Address) (entries : List Entry) (first : Bool)
  | emit (piece : FormatPiece)

/-- Maximum number of entering containers on a branch. -/
def aggregateRenderDepth : Nat := 64

/-- Work is charged per task, including revisits through aliases. This bounds
unfolding even when the input heap is a small shared acyclic graph. -/
def aggregateRenderWork : Nat := 4 * sequenceSizeLimit

def tupleEnd : List Lists.Value → FormatPiece
  | [_] => .bytes #[44, 41]
  | _ => .byte 41

def codepointSuffix (ordinal : Bool) : Array UInt8 :=
  (if ordinal then ".codepoint_ords()" else ".codepoints()").toUTF8.data

def renderTask (heap : Heap) (kind : StringRender) (task : RenderTask) (rest : List RenderTask) :
    Except Error (List RenderTask × Option FormatPiece) :=
  match task with
  | .emit piece => .ok (rest, some piece)
  | .fields _ _ [] _ => .ok (rest, none)
  | .fields depth active (value :: values) first =>
    .ok (.visit depth active value :: .fields depth active values false :: rest,
      if first then none else some (.bytes #[44, 32]))
  | .entries _ _ _ [] _ => .ok (rest, none)
  | .entries depth active address (entry :: entries) first =>
    -- Print the original key, not its canonical comparison code. Only value
    -- descent adds the dictionary to the path, as in Go's writer.
    .ok (.visit depth active entry.key :: .emit (.bytes #[58, 32]) ::
      .visit depth (.dict address :: active) entry.value :: .entries depth active address entries false :: rest,
      if first then none else some (.bytes #[44, 32]))
  | .visit depth active (.dict address) =>
    if .dict address ∈ active then .error (.renderDictCycle address) else
    match depth with
    | 0 => .error .renderDepthLimit
    | depth + 1 =>
      match heap[address]? with
      | none => .error (.danglingAddress address)
      | some ⟨.dict entries, _⟩ =>
        .ok (.entries depth active address entries true :: .emit (.byte 125) :: rest, some (.byte 123))
      | some _ => .error (.wrongCellKind address)
  | .visit depth active (.list address) =>
    if .list address ∈ active then .error (.renderListCycle address) else
    match depth with
    | 0 => .error .renderDepthLimit
    | depth + 1 =>
      match heap[address]? with
      | none => .error (.danglingAddress address)
      | some ⟨.list values, _⟩ =>
        .ok (.fields depth (.list address :: active) values true :: .emit (.byte 93) :: rest, some (.byte 91))
      | some _ => .error (.wrongCellKind address)
  | .visit depth active (.tuple address) =>
    match depth with
    | 0 => .error .renderDepthLimit
    | depth + 1 =>
      match heap.tupleFields address with
      | .error error => .error error
      | .ok values =>
        .ok (.fields depth active values true :: .emit (tupleEnd values) :: rest, some (.byte 40))
  | .visit depth active (.set address) =>
    match depth with
    | 0 => .error .renderDepthLimit
    | depth + 1 =>
      match heap[address]? with
      | none => .error (.danglingAddress address)
      | some ⟨.set members, _⟩ =>
        -- Use the stored representatives, not hash codes or bucket order.
        .ok (.fields depth active members true :: .emit (.bytes #[93, 41]) :: rest,
          some (.bytes #[115, 101, 116, 40, 91]))
      | some _ => .error (.wrongCellKind address)
  | .visit _ _ (.moduleObj address) => do
    let (tag, _) ← heap.objectData address
    match tag with
    | .module name =>
      .ok (.emit (.quoted name) :: .emit (.byte 62) :: rest, some (.bytes "<module ".toUTF8.data))
    | .host kind => .ok (rest, some (.bytes kind.name.toUTF8.data))
  | .visit _ _ (.stringElemOrds bytes) =>
    .ok (.emit (.bytes ".elem_ords()".toUTF8.data) :: rest, some (.quoted bytes))
  | .visit _ _ (.stringCodepoints ordinal bytes) =>
    .ok (.emit (.bytes (codepointSuffix ordinal)) :: rest, some (.quoted bytes))
  | .visit _ _ value =>
    match renderFormat true value with
    | .ok piece => .ok (rest, some piece)
    | .error _ => .error (.builtinType (.stringRender kind) value)

/-- Pure depth-first planning. The output fragments are accumulated in reverse;
quoted leaves keep their input bytes until final size preflight. -/
def scanRenderTasks (step : RenderTask → List RenderTask → Except Error (List RenderTask × Option FormatPiece)) :
    Nat → List RenderTask → List FormatPiece → Except Error (List FormatPiece)
  | _, [], reversed => .ok reversed.reverse
  | 0, _ :: _, _ => .error .renderWorkLimit
  | fuel + 1, task :: rest, reversed =>
    match step task rest with
    | .error error => .error error
    | .ok (tasks, piece) => scanRenderTasks step fuel tasks (piece.toList ++ reversed)

def scanAggregate (heap : Heap) (kind : StringRender) := scanRenderTasks (renderTask heap kind)

/-- Charge quoted input bytes on each occurrence, before decoding or measuring
any quote. Repeated large strings cannot force unbounded quote preflight work. -/
def quoteInputSize : FormatPiece → Nat
  | .quoted bytes => bytes.size
  | _ => 0

def packAggregate (pieces : List FormatPiece) : Except Error Lists.Value :=
  if aggregateRenderWork < (pieces.map quoteInputSize).sum then .error .renderWorkLimit else do
    checkSequenceSize (pieces.map FormatPiece.size).sum
    return Lists.Value.ofStringBytes (pieces.flatMap FormatPiece.contents).toArray

def isRenderAggregate : Lists.Value → Bool
  | .list _ | .tuple _ | .dict _ | .set _ => true
  | _ => false

def usesRenderPlan : Lists.Value → Bool
  | .moduleObj _ | .stringElemOrds _ | .stringCodepoints _ _ => true
  | value => isRenderAggregate value

/-- The stock call reads the heap reached by operand preparation. Both stock
conversions quote strings inside containers, just as `repr` does. -/
def stringRenderIn (heap : Heap) (kind : StringRender) (value : Lists.Value) : Except Error Lists.Value :=
  if usesRenderPlan value then
    (scanAggregate heap kind aggregateRenderWork [.visit aggregateRenderDepth [] value] []).bind packAggregate
  else stringRenderQuery kind value

def stringRenderInAt (kind : StringRender) (value : Lists.Value) : Meaning Lists.Value := fun state =>
  fromExcept (stringRenderIn state.heap kind value) state

end Silmaril.Languages.Starlark.Functions.Builtins
