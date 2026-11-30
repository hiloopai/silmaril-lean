module

public import Silmaril.Formats.Xarray.Defs

/-! Positional selection and exact named-axis broadcasting for logical Xarray tensors. -/

namespace Silmaril.Formats.Xarray

universe u v w r s

variable {α : Type u} {attr : Type v} {label : Type w} {β : Type r} {γ : Type s}

@[expose] public section

/-- Convert concrete positions to an index by checking the rank and every extent. -/
def Shape.Index.ofPositions? : (shape : Shape) → List Nat → Option shape.Index
  | [], [] => some ()
  | extent :: shape, i :: is => do
    if bound : i < extent then
      let tail ← ofPositions? shape is
      some (⟨i, bound⟩, tail)
    else none
  | _, _ => none

/-- Read the positions of a logical index in axis order. -/
def Shape.Index.toPositions : (shape : Shape) → shape.Index → List Nat
  | [], () => []
  | _ :: shape, (i, tail) => i.val :: toPositions shape tail

/-- Read a cell at zero-based positions in the variable's axis order. -/
def Variable.get? (value : Variable α attr) (positions : List Nat) : Option α :=
  (Shape.Index.ofPositions? (shapeOf value.axes) positions).map value.values

end

/-- Insert a fixed position back into a tuple on the remaining axes. -/
private def selectAxis? (name : String) (position : Nat) : (axes : List Axis) →
    Option ((remaining : List Axis) × Tensor (shapeOf remaining) (shapeOf axes).Index)
  | [] => none
  | axis :: axes => do
    if axis.name == name then
      if bound : position < axis.extent then
        some ⟨axes, fun index => (⟨position, bound⟩, index)⟩
      else none
    else
      let ⟨remaining, insert⟩ ← selectAxis? name position axes
      some ⟨axis :: remaining, fun (i, index) => (i, insert index)⟩

/-- Select a zero-based position by axis name, dropping that axis. -/
public def Variable.isel? (value : Variable α attr) (name : String) (position : Nat) :
    Option (Variable α attr) := do
  if !value.valid then none else
    let some ⟨axes, insert⟩ := selectAxis? name position value.axes | none
    some { axes, values := value.values ∘ insert, attrs := value.attrs }

private def Dataset.dataVariable? (dataset : Dataset α label attr) (name : String) :
    Option (Variable α attr) :=
  (dataset.dataVars.find? fun entry => entry.1 == name).map Prod.snd

/-- Select the unique position of a label in a local dimension index. -/
public def Dataset.sel? [DecidableEq label] (dataset : Dataset α label attr)
    (variableName axisName : String) (target : label) : Option (Variable α attr) := do
  if !dataset.valid then none else
    let some value := dataset.dataVariable? variableName | none
    let some coord := dataset.index? axisName | none
    let hasLabel := fun candidate => decide (target = candidate)
    if coord.labels.countP hasLabel != 1 then none else
      let some position := coord.labels.findIdx? hasLabel | none
      value.isel? axisName position

/-- Find the typed position of a source axis in an output position tuple. -/
private def axisPosition? (source : Axis) :
    (output : List Axis) → Option (Tensor (shapeOf output) (Fin source.extent))
  | [] => none
  | axis :: axes => do
    if axis.name == source.name then
      if extent : axis.extent = source.extent then
        some (fun (i, _) => i.cast extent)
      else none
    else
      let position ← axisPosition? source axes
      some (fun (_, tail) => position tail)

/-- Build an input index from an output index, ignoring output-only axes. -/
private def project? (output : List Axis) : (source : List Axis) →
    Option (Tensor (shapeOf output) (shapeOf source).Index)
  | [] => some (fun _ => ())
  | axis :: axes => do
    let head ← axisPosition? axis output
    let tail ← project? output axes
    some (fun index => (head index, tail index))

private def indexesAgree [DecidableEq label] (left : Dataset α label attr)
    (right : Dataset β label attr) (name : String) : Bool :=
  match left.index? name, right.index? name with
  | some a, some b => decide (a.labels = b.labels)
  | none, none => true
  | _, _ => false

/-- Combine two data variables by exact shared-axis alignment and broadcast over
    axes absent from either variable. The output order is left axes, then right-only axes. -/
public def Dataset.zipExact? [DecidableEq label] (left : Dataset α label attr) (leftName : String)
    (right : Dataset β label attr) (rightName : String) (combine : α → β → γ) :
    Option (Variable γ attr) := do
  if !(left.valid && right.valid) then none else
    let some a := left.dataVariable? leftName | none
    let some b := right.dataVariable? rightName | none
    let leftNames := a.axes.map Axis.name
    if !(b.axes.all fun axis => !leftNames.contains axis.name ||
        indexesAgree left right axis.name) then none else
      let axes := a.axes ++ b.axes.filter (fun axis => !leftNames.contains axis.name)
      let some leftIndex := project? axes a.axes | none
      let some rightIndex := project? axes b.axes | none
      some { axes
             values := fun index => combine (a.values (leftIndex index)) (b.values (rightIndex index)) }

end Silmaril.Formats.Xarray
