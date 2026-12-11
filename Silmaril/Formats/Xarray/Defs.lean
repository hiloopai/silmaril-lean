module

/-! # Xarray datasets and DataTrees

A subset of the [dataset data model](https://docs.xarray.dev/en/stable/user-guide/data-structures.html#dataset)
and [DataTree alignment and inheritance](https://docs.xarray.dev/en/stable/user-guide/hierarchical-data.html#alignment-and-coordinate-inheritance).
See `docs/projects/databases/xarray.md` for the scope rules and their relationship to xarray.
-/

@[expose] public section

namespace Silmaril.Formats.Xarray

universe u v w

/-- One named axis of a variable. Its position in the axis list determines its tensor axis. -/
structure Axis where
  name : String
  extent : Nat
  deriving DecidableEq, BEq, Repr

abbrev Shape := List Nat

/-- The concrete positional shape, using the same convention as the static MLIR tensor model. -/
def shapeOf (axes : List Axis) : Shape :=
  axes.map Axis.extent

/-- An in-bounds positional index. The scalar index is `Unit`. -/
def Shape.Index : Shape → Type
  | [] => Unit
  | extent :: shape => Fin extent × Index shape

/-- Logical elements observed at positional indices. -/
abbrev Tensor (shape : Shape) (α : Type u) := shape.Index → α

abbrev Attributes (attr : Type v) := List (String × attr)

def Attributes.valid {attr : Type v} (attrs : Attributes attr) : Bool :=
  decide (attrs.map Prod.fst).Nodup

/-- An ordered list of axes fixes the shape of the variable's logical tensor. -/
structure Variable (α : Type u) (attr : Type v) where
  axes : List Axis
  values : Tensor (shapeOf axes) α
  attrs : Attributes attr := []

def Variable.valid {α : Type u} {attr : Type v} (value : Variable α attr) : Bool :=
  decide (value.axes.map Axis.name).Nodup && value.attrs.valid

/-- A one-dimensional coordinate named for its axis. Its ordered labels are also the
    index values when `indexed` is true. -/
structure DimensionCoordinate (label : Type w) (attr : Type v) where
  name : String
  labels : List label
  indexed : Bool := true
  attrs : Attributes attr := []

def DimensionCoordinate.axis {label : Type w} {attr : Type v}
    (coord : DimensionCoordinate label attr) : Axis :=
  ⟨coord.name, coord.labels.length⟩

def DimensionCoordinate.labelAt {label : Type w} {attr : Type v}
    (coord : DimensionCoordinate label attr) (i : Fin coord.labels.length) : label :=
  coord.labels[i]

inductive Coordinate (α : Type u) (label : Type w) (attr : Type v) where
  | dimension (value : DimensionCoordinate label attr)
  | auxiliary (name : String) (value : Variable α attr)

variable {α : Type u} {label : Type w} {attr : Type v}

def Coordinate.name : Coordinate α label attr → String
  | .dimension value => value.name
  | .auxiliary name _ => name

def Coordinate.axes : Coordinate α label attr → List Axis
  | .dimension value => [value.axis]
  | .auxiliary _ value => value.axes

structure Dataset (α : Type u) (label : Type w) (attr : Type v) where
  dataVars : List (String × Variable α attr) := []
  coords : List (Coordinate α label attr) := []
  attrs : Attributes attr := []

namespace Dataset

/-- Dimensions used by local data variables and coordinates, in first occurrence order.
    Conflicting extents remain visible here and fail validity. -/
def dimensions (dataset : Dataset α label attr) : List Axis :=
  ((dataset.dataVars.flatMap fun entry => entry.2.axes) ++
    (dataset.coords.flatMap Coordinate.axes)).eraseDups

def extent? (dataset : Dataset α label attr) (name : String) : Option Nat :=
  (dataset.dimensions.find? fun axis => axis.name == name).map Axis.extent

def coordinate? (dataset : Dataset α label attr) (name : String) : Option (Coordinate α label attr) :=
  dataset.coords.find? fun coord => coord.name == name

def index? (dataset : Dataset α label attr) (name : String) :
    Option (DimensionCoordinate label attr) :=
  match dataset.coordinate? name with
  | some (.dimension value) => if value.indexed then some value else none
  | _ => none

def variableNames (dataset : Dataset α label attr) : List String :=
  dataset.dataVars.map Prod.fst ++ dataset.coords.map Coordinate.name

/-- All occurrences of an axis name have a common extent. Dataset variable names are
    unique across both roles, with dimension names reserved for dimension coordinates. -/
def valid (dataset : Dataset α label attr) : Bool :=
  let dimensionNames := dataset.dimensions.map Axis.name
  decide dimensionNames.Nodup &&
    decide dataset.variableNames.Nodup &&
    dataset.attrs.valid &&
    dataset.dataVars.all (fun (name, value) => !dimensionNames.contains name && value.valid) &&
    dataset.coords.all fun
      | .dimension value => value.attrs.valid
      | .auxiliary name value => !dimensionNames.contains name && value.valid

/-- The test for one local axis against an ancestor dataset. If both sides have an
    index on that axis, compare the complete label sequences in position order. -/
def axisAlignsWith [DecidableEq label] (dataset ancestor : Dataset α label attr) (axis : Axis) :
    Bool :=
  match ancestor.extent? axis.name with
  | none => true
  | some extent =>
    axis.extent == extent &&
      match dataset.index? axis.name, ancestor.index? axis.name with
      | some localIndex, some ancestorIndex => decide (localIndex.labels = ancestorIndex.labels)
      | _, _ => true

/-- Exact agreement on dimensions shared by two valid datasets, oriented from a node
    to an ancestor. -/
def alignsWith [DecidableEq label] (dataset ancestor : Dataset α label attr) : Bool :=
  dataset.dimensions.all (dataset.axisAlignsWith ancestor)

end Dataset

/-- The local dataset and its strict ancestors, nearest first. -/
structure NodeScope (α : Type u) (label : Type w) (attr : Type v) where
  localDataset : Dataset α label attr
  ancestors : List (Dataset α label attr)

/-- For a locally used dimension without a local coordinate, look for the nearest
    ancestral index of matching extent. The search crosses intermediate nodes that have
    no index for this dimension. -/
def NodeScope.inheritedIndex? (scope : NodeScope α label attr) (name : String) :
    Option (DimensionCoordinate label attr) :=
  match scope.localDataset.extent? name, scope.localDataset.coordinate? name with
  | some extent, none =>
    scope.ancestors.findSome? fun ancestor => do
      let coord ← ancestor.index? name
      if coord.labels.length == extent then some coord else none
  | _, _ => none

/-- Local coordinates have priority, including dimension labels with no index. -/
def NodeScope.coordinate? (scope : NodeScope α label attr) (name : String) :
    Option (Coordinate α label attr) :=
  scope.localDataset.coordinate? name <|> (scope.inheritedIndex? name).map Coordinate.dimension

/-- An unnamed root contains a local dataset and children keyed by segment. -/
inductive DataTree (α : Type u) (label : Type w) (attr : Type v) where
  | node (dataset : Dataset α label attr) (children : List (String × DataTree α label attr))

/-- A path relative to the root, with `[]` denoting the root. -/
abbrev Path := List String

def validSegment (segment : String) : Bool :=
  !segment.isEmpty && segment != "." && segment != ".." && !segment.contains '/'

namespace DataTree

/-- Find a group and its scope by exact child segments. On a valid tree each step
    has at most one matching child. -/
def lookup (tree : DataTree α label attr) (path : Path) : Option (NodeScope α label attr) :=
  go path tree []
where
  go : Path → DataTree α label attr → List (Dataset α label attr) → Option (NodeScope α label attr)
    | [], .node dataset _, ancestors => some ⟨dataset, ancestors⟩
    | name :: rest, .node dataset children, ancestors => do
      if !validSegment name then none
      else
        let (_, child) ← children.find? (fun entry => entry.1 == name)
        go rest child (dataset :: ancestors)

/-- Check local dataset validity, child names, and alignment along each root-to-node chain. -/
def valid [DecidableEq label] (tree : DataTree α label attr) : Bool :=
  go tree []
where
  go (tree : DataTree α label attr) (ancestors : List (Dataset α label attr)) : Bool :=
    match tree with
    | .node dataset children =>
      let scope : NodeScope α label attr := ⟨dataset, ancestors⟩
      dataset.valid &&
        ancestors.all (dataset.alignsWith ·) &&
        decide (children.map Prod.fst).Nodup &&
        children.attach.all (fun ⟨(name, child), _member⟩ =>
          validSegment name && !dataset.variableNames.contains name &&
            (scope.inheritedIndex? name).isNone && go child (dataset :: ancestors))
  termination_by sizeOf tree
  decreasing_by
    have := List.sizeOf_lt_of_mem _member
    simp_all only [Prod.mk.sizeOf_spec, DataTree.node.sizeOf_spec]
    omega

end DataTree

end Silmaril.Formats.Xarray
