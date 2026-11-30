module

/-! # ONNX top-level graph structure

This subset describes a single graph of named values and ordered nodes. Graph inputs
and dense initializer bindings are disjoint sources. ONNX IR ≥ 4 allows standalone
initializers and also allows an initializer to provide a default for a same-named
top-level input. This subset admits standalone initializers only. Each graph output
names an existing input, initializer, or node result. Output names are distinct within
the output list. A resolved value may be used by multiple node inputs, including
multiple ports of the same node.

Graph names, node labels, operator identifiers, dimension symbols, and value names
have separate roles. Named nodes have distinct labels within the graph. The checker
requires nonempty graph, value, present node, and operator names, and uses exact string
equality for name resolution. ONNX's recommended identifier syntax is left unchecked.
Each node's input and output lists retain positional slots. `none` represents an
explicit empty-string port in ONNX, and a shorter list represents absent trailing
slots. `some ""` is invalid in either list. Omitted ports neither use nor define a value.
Operator schemas determine arity and which slots may be omitted.

Graph input and output annotations require a rank and may contain concrete, symbolic,
or unknown extents. Symbolic spelling is retained. The structural checker imposes no
dimension equations or type compatibility constraints. Initializers have concrete
logical shapes and element types. The coordinate interpretation of `ConcreteShape`
matches [`Silmaril.MLIR.Tensor.Shape` and `Index`](../../SSA/MLIR/Tensor/Defs.lean).
An initializer descriptor supplies no element payload, byte count, layout, or guarantee
about physical bytes. This applies equally to ONNX's inline and external encodings.

IR version and operator-set imports are metadata in this model. The checker covers
graph names and wiring only. Schema selection, attributes, type checking and inference,
subgraphs and lexical capture, local functions, sparse tensors, and payload access
are outside this subset. A successful check establishes the structural rules below.

## Upstream references (ONNX v1.20.1)

* [Graphs and namespaces](https://github.com/onnx/onnx/blob/d3f6b795aedb48eaecc881bf5e8f5dd6efbe25b3/docs/IR.md#graphs)
* [Static optional inputs and outputs](https://github.com/onnx/onnx/blob/d3f6b795aedb48eaecc881bf5e8f5dd6efbe25b3/docs/IR.md#static-optional)
* [External tensor data](https://github.com/onnx/onnx/blob/d3f6b795aedb48eaecc881bf5e8f5dd6efbe25b3/docs/IR.md#external-tensor-data)
* [Static tensor shapes](https://github.com/onnx/onnx/blob/d3f6b795aedb48eaecc881bf5e8f5dd6efbe25b3/docs/IR.md#static-tensor-shapes)
* [Model, graph, node, and tensor messages](https://github.com/onnx/onnx/blob/d3f6b795aedb48eaecc881bf5e8f5dd6efbe25b3/onnx/onnx.proto)
-/

@[expose] public section

namespace Silmaril.Formats.ONNX

/-- Names in a graph's value namespace. Binding and use sites are checked by the graph. -/
abbrev ValueName := String

/-- Supported logical tensor element types, with no storage encoding attached. -/
inductive DType where
  | bool
  | int8 | int16 | int32 | int64
  | uint8 | uint16 | uint32 | uint64
  | float16 | bfloat16 | float32 | float64
  deriving DecidableEq, Repr

/-- Concrete logical extents in axis order. The empty list is the scalar shape. -/
abbrev ConcreteShape := List Nat

/-- A logical coordinate contains one in-bounds index per axis. A scalar has one
coordinate, and a zero extent yields no coordinates. -/
def ConcreteShape.Index : ConcreteShape → Type
  | [] => Unit
  | extent :: rest => Fin extent × Index rest

/-- A dimension in a known-rank graph interface annotation. -/
inductive Dimension where
  | concrete (extent : Nat)
  | symbolic (symbol : String)
  | unknown
  deriving DecidableEq, Repr

/-- The declared tensor type and shape of a named graph input or output. -/
structure ValueInfo where
  name : ValueName
  dtype : DType
  shape : List Dimension
  deriving DecidableEq, Repr

/-- A dense initializer's logical tensor descriptor. -/
structure TensorDesc where
  dtype : DType
  shape : ConcreteShape
  deriving DecidableEq, Repr

/-- The initializer introduces an entry value with the given logical descriptor. -/
structure Initializer where
  name : ValueName
  tensor : TensorDesc
  deriving DecidableEq, Repr

/-- An operator identifier in its domain. The empty domain denotes the default ONNX domain. -/
structure OperatorRef where
  domain : String
  opType : String
  deriving DecidableEq, Repr

/-- A node's optional diagnostic label and its ordered input and output slots. -/
structure Node where
  name : Option String := none
  operator : OperatorRef
  inputs : List (Option ValueName)
  outputs : List (Option ValueName)
  deriving DecidableEq, Repr

/-- A graph's inputs, initializer bindings, ordered nodes, and output uses. -/
structure Graph where
  name : String
  inputs : List ValueInfo
  initializers : List Initializer
  nodes : List Node
  outputs : List ValueInfo
  deriving DecidableEq, Repr

/-- A recorded operator-set version for a domain. -/
structure OpsetImport where
  domain : String
  version : Nat
  deriving DecidableEq, Repr

/-- The top-level graph and the model's recorded IR and operator-set versions. -/
structure Model where
  irVersion : Nat
  opsetImports : List OpsetImport
  graph : Graph
  deriving DecidableEq, Repr

/-- Value uses, in port order, ignoring omitted input slots. -/
def Node.inputNames (node : Node) : List ValueName := node.inputs.filterMap id

/-- Value definitions, in port order, ignoring omitted output slots. -/
def Node.outputNames (node : Node) : List ValueName := node.outputs.filterMap id

/-- At each node, all named inputs must resolve before any of its outputs are added. -/
def Node.InputsResolveInOrder : List ValueName → List Node → Prop
  | _, [] => True
  | available, node :: rest =>
    (∀ name ∈ node.inputNames, name ∈ available) ∧
      InputsResolveInOrder (available ++ node.outputNames) rest

instance Node.instDecidableInputsResolveInOrder (available : List ValueName) (nodes : List Node) :
    Decidable (Node.InputsResolveInOrder available nodes) :=
  match nodes with
  | [] => isTrue trivial
  | node :: rest =>
    letI := Node.instDecidableInputsResolveInOrder (available ++ node.outputNames) rest
    inferInstanceAs (Decidable ((∀ name ∈ node.inputNames, name ∈ available) ∧
      Node.InputsResolveInOrder (available ++ node.outputNames) rest))

/-- The names available before the first node. -/
def Graph.entryNames (graph : Graph) : List ValueName :=
  graph.inputs.map ValueInfo.name ++ graph.initializers.map Initializer.name

/-- Every value definition, including definitions unused by any node or graph output. -/
def Graph.definitionNames (graph : Graph) : List ValueName :=
  graph.entryNames ++ graph.nodes.flatMap Node.outputNames

/-- A list of distinct, nonempty names in one role. -/
def DistinctNonempty (names : List String) : Prop := "" ∉ names ∧ names.Nodup

instance (names : List String) : Decidable (DistinctNonempty names) :=
  inferInstanceAs (Decidable ("" ∉ names ∧ names.Nodup))

/-- Local names, single assignment, output resolution, and topological input resolution
for the flat graph subset. -/
def Graph.StructurallyWellFormed (graph : Graph) : Prop :=
  graph.name ≠ "" ∧
  DistinctNonempty graph.definitionNames ∧
  DistinctNonempty (graph.nodes.filterMap Node.name) ∧
  (∀ node ∈ graph.nodes, node.operator.opType ≠ "") ∧
  DistinctNonempty (graph.outputs.map ValueInfo.name) ∧
  (∀ output ∈ graph.outputs, output.name ∈ graph.definitionNames) ∧
  Node.InputsResolveInOrder graph.entryNames graph.nodes

instance (graph : Graph) : Decidable graph.StructurallyWellFormed := by
  unfold Graph.StructurallyWellFormed
  infer_instance

/-- Decide the structural graph contract. -/
def Graph.checkStructure (graph : Graph) : Bool := decide graph.StructurallyWellFormed

end Silmaril.Formats.ONNX
