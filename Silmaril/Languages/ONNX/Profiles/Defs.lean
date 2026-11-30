module

public import Silmaril.Formats.ONNX.Defs

/-! # Exact ONNX profiles for concrete, single-result tensor operators -/

@[expose] public section

namespace Silmaril.Languages.ONNX

open Silmaril.Formats.ONNX

/-- One supported monomorphic operator signature at an exact imported opset version.
A row lists all input ports in order and the single, required output port. -/
structure Schema where
  operator : OperatorRef
  opsetVersion : Nat
  inputs : List TensorDesc
  output : TensorDesc
  deriving DecidableEq, Repr

/-- A profile pins an IR version and an exact table of domain imports. The catalog lists
supported signatures and may be reused by profiles with different imports. -/
structure Profile where
  irVersion : Nat
  opsetImports : List OpsetImport
  catalog : List Schema
  irVersion_ge_four : 4 ≤ irVersion
  uniqueDomains : (opsetImports.map OpsetImport.domain).Nodup
  positiveOpsets : ∀ entry ∈ opsetImports, 0 < entry.version

/-- Select a catalog entry at the version imported for the operator's domain. Catalog entries
for other domain versions are inert. Multiple rows can admit different concrete overloads. -/
def Profile.Supports (p : Profile) (op : OperatorRef) (inputs : List TensorDesc)
    (output : TensorDesc) : Prop :=
  op.opType ≠ "" ∧ ∃ entry ∈ p.opsetImports,
    entry.domain = op.domain ∧ ⟨op, entry.version, inputs, output⟩ ∈ p.catalog

instance (p : Profile) (op : OperatorRef) (inputs : List TensorDesc) (output : TensorDesc) :
    Decidable (p.Supports op inputs output) := by
  unfold Profile.Supports
  infer_instance

/-- The recorded versions must match the profile, up to permutation of the domain imports. -/
def Profile.MatchesMetadata (p : Profile) (m : Model) : Prop :=
  m.irVersion = p.irVersion ∧ m.opsetImports.Perm p.opsetImports

instance (p : Profile) (m : Model) : Decidable (p.MatchesMetadata m) := by
  unfold Profile.MatchesMetadata
  infer_instance

/-- Check one node against the supplied value types. Every input slot must be present and there
must be exactly one present output slot. Operator matching includes the domain and port order. -/
def Profile.SupportsNode (p : Profile) (typeOf : ValueName → TensorDesc) (node : Node) : Prop :=
  (∀ slot ∈ node.inputs, slot.isSome = true) ∧
    node.outputs.length = 1 ∧
    ∃ output ∈ node.outputNames,
      p.Supports node.operator (node.inputNames.map typeOf) (typeOf output)

instance (p : Profile) (typeOf : ValueName → TensorDesc) (node : Node) :
    Decidable (p.SupportsNode typeOf node) := by
  unfold Profile.SupportsNode
  infer_instance

/-- A concrete tensor descriptor matches a graph annotation if element type and every extent
are stated exactly. -/
def MatchesTensor (info : ValueInfo) (tensor : TensorDesc) : Prop :=
  info.dtype = tensor.dtype ∧ info.shape = tensor.shape.map Dimension.concrete

instance (info : ValueInfo) (tensor : TensorDesc) : Decidable (MatchesTensor info tensor) := by
  unfold MatchesTensor
  infer_instance

/-- Check a supplied assignment of tensor descriptors to names. This combines exact model
metadata, structural graph validity, and concrete port types, including the graph interface
and the declared initializer descriptors. -/
def Profile.AdmitsModel (p : Profile) (m : Model) (typeOf : ValueName → TensorDesc) : Prop :=
  p.MatchesMetadata m ∧ m.graph.StructurallyWellFormed ∧
    (∀ input ∈ m.graph.inputs, MatchesTensor input (typeOf input.name)) ∧
    (∀ init ∈ m.graph.initializers, typeOf init.name = init.tensor) ∧
    (∀ node ∈ m.graph.nodes, p.SupportsNode typeOf node) ∧
    (∀ output ∈ m.graph.outputs, MatchesTensor output (typeOf output.name))

instance (p : Profile) (m : Model) (typeOf : ValueName → TensorDesc) :
    Decidable (p.AdmitsModel m typeOf) := by
  unfold Profile.AdmitsModel
  infer_instance

end Silmaril.Languages.ONNX
