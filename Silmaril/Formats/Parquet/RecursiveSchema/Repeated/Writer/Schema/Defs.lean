module

public import Silmaril.Formats.Parquet.NestedPoint.Multi.Writer.Defs
public import Silmaril.Formats.Parquet.ListFile.Writer.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Defs

/-! An opt-in inverse for the signed recursive Parquet declaration profile. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Writer.Schema

open RecursiveSchema (Kind)
open Arrow.RecursiveSchema (IpcKind LogicalKind)

@[expose] public section

inductive Entry where
  | leaf (name : String) (nullable : Bool) (kind : Kind)
  | boolean (name : String) (nullable : Bool)
  | byteArray (name : String) (nullable : Bool)
  | struct (name : String) (nullable : Bool) (children : Nat)
  | list (name : String) (nullable : Bool)
  | wrapper
  deriving DecidableEq, Repr

def repetition (nullable : Bool) : Footer.Repetition :=
  if nullable then .optional else .required

def Entry.element : Entry → Footer.SchemaElement
  | .leaf name nullable kind => ⟨some kind.physical, none, some (repetition nullable), name, none⟩
  | .boolean name nullable => ⟨some .boolean, none, some (repetition nullable), name, none⟩
  | .byteArray name nullable => ⟨some .byteArray, none, some (repetition nullable), name, none⟩
  | .struct name nullable children => ⟨none, none, some (repetition nullable), name, some children⟩
  | .list name nullable => ⟨none, none, some (repetition nullable), name, some 1⟩
  | .wrapper => ⟨none, none, some .repeated, "list", some 1⟩

structure Plan where
  roots : Nat
  entries : List Entry

def Plan.schema (plan : Plan) : List Footer.SchemaElement :=
  FlatInt32Writer.Compact.schemaRoot plan.roots :: plan.entries.map Entry.element

structure Limits where
  snapshot : Snapshot.Limits := {}
  maxFields : Nat := 4096
  maxFileBytes : Nat := 256 * 1024 * 1024

def Limits.fileBytes (limits : Limits) : Nat := min limits.maxFileBytes (2^63 - 1)

inductive Error where
  | emptyRoot
  | depth (parent : List String)
  | fieldLimit
  | missingName (parent : List String)
  | nameBudget (path : List String)
  | duplicate (path : List String)
  | arity (path : List String) (kind : Arrow.RecursiveSchema.Wire.Kind) (count : Nat)
  | booleanArity (path : List String) (count : Nat)
  | byteArrayArity (path : List String) (count : Nat)
  | nestedList (path : List String)
  | listElementName (path : List String)
  | fileLimit
  | compact (cause : FlatInt32Writer.Compact.Error)
  | openReadback (cause : Repeated.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

/-- Parquet footer planning can admit a binary leaf independently of any
Arrow IPC record layout. -/
inductive FieldType where
  | ordinary (kind : LogicalKind)
  | byteArray

class PlanKind (A : Type) where
  fieldType : A → FieldType
  canonicalListNames : Bool := false

instance {A : Type} [IpcKind A] : PlanKind A where
  fieldType := .ordinary ∘ IpcKind.logical

def planSiblings {A : Type} (parent : List String)
    (visit : Arrow.RecursiveSchema.Field A → Nat → Except Error (List Entry × Nat))
    (fields : List (Arrow.RecursiveSchema.Field A)) (remaining : Nat) : Except Error (List Entry × Nat) :=
  go fields remaining {}
where
  go : List (Arrow.RecursiveSchema.Field A) → Nat → Std.HashSet String → Except Error (List Entry × Nat)
    | [], remaining, _ => .ok ([], remaining)
    | field@(.node name _ _ _) :: rest, remaining, names => do
      let some name := name | throw (.missingName parent)
      if names.contains name then throw (.duplicate (parent ++ [name]))
      let (first, remaining) ← visit field remaining
      let (tail, remaining) ← go rest remaining (names.insert name)
      return (first ++ tail, remaining)

def planFieldForKind {A : Type} [PlanKind A] (nameBytes : Nat) (allowNested : Bool) :
    Nat → Bool → List String → Arrow.RecursiveSchema.Field A → Nat → Except Error (List Entry × Nat)
  | 0, _, parent, _, _ => .error (.depth parent)
  | _ + 1, _, _, _, 0 => .error .fieldLimit
  | depth + 1, repeated, parent, .node name nullable kind children, remaining + 1 => do
    let some name := name | throw (.missingName parent)
    let path := parent ++ [name]
    if name.utf8ByteSize > nameBytes then throw (.nameBudget path)
    match PlanKind.fieldType kind with
    | .byteArray =>
      if !children.isEmpty then throw (.byteArrayArity path children.length)
      return ([.byteArray name nullable], remaining)
    | .ordinary .boolean =>
      if !children.isEmpty then throw (.booleanArity path children.length)
      return ([.boolean name nullable], remaining)
    | .ordinary (.wire wire) =>
      match wire with
      | .int32 | .int64 =>
        let narrow := wire == .int32
        if !children.isEmpty then throw (.arity path (if narrow then .int32 else .int64) children.length)
        return ([.leaf name nullable (if narrow then .int32 else .int64)], remaining)
      | .struct =>
        if children.isEmpty then throw (.arity path .struct 0)
        let (entries, remaining) ← planSiblings path (planFieldForKind nameBytes allowNested depth repeated path)
          children remaining
        return (.struct name nullable children.length :: entries, remaining)
      | .list =>
        if repeated && !allowNested then throw (.nestedList path)
        let [child] := children | throw (.arity path .list children.length)
        let depth + 1 := depth | throw (.depth path)
        let remaining + 1 := remaining | throw .fieldLimit
        let (entries, remaining) ← planFieldForKind nameBytes allowNested depth true (path ++ ["list"]) child remaining
        if PlanKind.canonicalListNames (A := A) then
          if let .node (some childName) _ _ _ := child then
            if childName != "element" then throw (.listElementName (path ++ ["list", childName]))
        return (.list name nullable :: .wrapper :: entries, remaining)

abbrev planFieldFor {A : Type} [IpcKind A] := planFieldForKind (A := A)

abbrev planFieldWith := planFieldFor (A := Arrow.RecursiveSchema.Wire.Kind)

def planField (nameBytes : Nat) := planFieldWith nameBytes false

def planForKind {A : Type} [PlanKind A] (limits : Limits) (allowNested : Bool) (schema : Arrow.RecursiveSchema.Schema A) : Except Error Plan := do
  if schema.fields.isEmpty then throw .emptyRoot
  let compact := limits.snapshot.footer.compact
  let names := compact.maxBinaryBytes
  if names < "schema".utf8ByteSize then throw (.nameBudget [])
  let budget := min limits.maxFields compact.maxCollectionSize
  if budget = 0 then throw .fieldLimit
  let (entries, _) ← planSiblings [] (planFieldForKind names allowNested (limits.snapshot.maxSchemaDepth - 1) false [])
    schema.fields (budget - 1)
  return ⟨schema.fields.length, entries⟩

abbrev planFor {A : Type} [IpcKind A] := planForKind (A := A)

abbrev planWith := planFor (A := Arrow.RecursiveSchema.Wire.Kind)

def plan (limits : Limits) (schema : Arrow.RecursiveSchema.Schema) : Except Error Plan :=
  planWith limits false schema

/-- Only actual emitted chunk extents are supplied by the file writer. -/
structure ColumnIndex (K : Type := Kind) where
  kind : K
  path : List String
  slots : Nat
  dataPageOffset : Nat
  size : Nat

def ColumnIndex.metadata {K : Type} [LeafKind K] (column : ColumnIndex K) : Footer.ColumnChunk :=
  ⟨0, ⟨LeafKind.physical column.kind, [0, 3], column.path, 0, column.slots, column.size, column.size,
    column.dataPageOffset, none, none, none, none⟩, none, none, none, none⟩

structure GroupIndex (K : Type := Kind) where
  rows : Nat
  columns : List (ColumnIndex K)

def GroupIndex.size {K : Type} (group : GroupIndex K) : Nat := (group.columns.map (·.size)).sum

def GroupIndex.metadata {K : Type} [LeafKind K] (group : GroupIndex K) : Footer.RowGroup :=
  ⟨group.columns.map ColumnIndex.metadata, group.size, group.rows, none, none⟩

def metadataFor {K : Type} [LeafKind K] (schema : Plan) (groups : List (GroupIndex K)) : Footer.Metadata :=
  ⟨1, schema.schema, (groups.map (·.rows)).sum, groups.map GroupIndex.metadata, none⟩

abbrev metadata := metadataFor (K := Kind)

namespace Compact

open FlatInt32Writer.Compact (Write field integer octet text listHeader root)

def entry : Entry → Write Unit
  | .leaf name nullable kind =>
    NestedPoint.Multi.Writer.Compact.leaf (if kind = .int32 then 1 else 2) nullable name
  | .boolean name nullable => NestedPoint.Multi.Writer.Compact.leaf 0 nullable name
  | .byteArray name nullable => NestedPoint.Multi.Writer.Compact.leaf 6 nullable name
  | .wrapper => ListFile.Writer.Compact.repeatedGroup
  | .struct name nullable children => do
    field 3 5
    integer .i32 (if nullable then 1 else 0)
    field 1 8
    text name
    field 1 5
    integer .i32 children
    octet 0
  | .list name nullable => do
    field 3 5
    integer .i32 (if nullable then 1 else 0)
    field 1 8
    text name
    field 1 5
    integer .i32 1
    field 1 5
    integer .i32 3
    field 4 12
    field 3 12
    octet 0
    octet 0
    octet 0

def physicalCode : Footer.PhysicalType → Nat
  | .boolean => 0
  | .int32 => 1
  | .int64 => 2
  | .int96 => 3
  | .float => 4
  | .double => 5
  | .byteArray => 6
  | .fixedLenByteArray => 7

def chunk {K : Type} [LeafKind K] (column : ColumnIndex K) : Write Unit := do
  field 2 6
  integer .i64 0
  field 1 12
  field 1 5
  integer .i32 (physicalCode (LeafKind.physical column.kind))
  field 1 9
  listHeader 5 2
  integer .i32 0
  integer .i32 3
  field 1 9
  listHeader 8 column.path.length
  for name in column.path do text name
  field 1 5
  integer .i32 0
  field 1 6
  integer .i64 column.slots
  field 1 6
  integer .i64 column.size
  field 1 6
  integer .i64 column.size
  field 2 6
  integer .i64 column.dataPageOffset
  octet 0
  octet 0

def group {K : Type} [LeafKind K] (index : GroupIndex K) : Write Unit := do
  field 1 9
  listHeader 12 index.columns.length
  for column in index.columns do chunk column
  field 1 6
  integer .i64 index.size
  field 1 6
  integer .i64 index.rows
  octet 0

def footer {K : Type} [LeafKind K] (schema : Plan) (groups : List (GroupIndex K)) : Write Unit := do
  field 1 5
  integer .i32 1
  field 1 9
  listHeader 12 (schema.entries.length + 1)
  root schema.roots
  for item in schema.entries do entry item
  field 1 6
  integer .i64 (groups.map (·.rows)).sum
  field 1 9
  listHeader 12 groups.length
  for index in groups do group index
  octet 0

def encodeFor {K : Type} [LeafKind K] (cap : Nat) (schema : Plan) (groups : List (GroupIndex K)) :
    Except FlatInt32Writer.Compact.Error Bytes :=
  ((footer schema groups).run ⟨cap, .empty⟩).map (·.2.bytes)

abbrev encode := encodeFor (K := Kind)

end Compact

structure Envelope where
  bytes : Bytes
  footer : Footer.Span

def footerCap (limits : Limits) (start : Nat) : Nat :=
  min limits.snapshot.footer.maxFooterBytes (min (2^32 - 1) (limits.fileBytes - start - 8))

/-- Assemble the ordinary PAR1 envelope with a bounded Compact footer. -/
def wrapFor {K : Type} [LeafKind K] (limits : Limits) (payload : Bytes) (schema : Plan)
    (groups : List (GroupIndex K)) :
    Except Error Envelope := do
  let start := 4 + payload.length
  if start + 8 > limits.fileBytes then throw .fileLimit
  let footer ← (Compact.encodeFor (footerCap limits start) schema groups).mapError .compact
  let bytes := (((Footer.magic.append payload).append footer).append
    (Bytes.ofList (KBytes.unpack 4 footer.length))).append Footer.magic
  return ⟨bytes, ⟨start, start + footer.length⟩⟩

abbrev wrap := wrapFor (K := Kind)

structure Checked (limits : Limits) where
  plan : Plan
  envelope : Envelope
  source : Repeated.Source limits.snapshot envelope.bytes

def equalFor {A : Type} [DecidableEq A] (depth : Nat)
    (left right : Arrow.RecursiveSchema.Schema A) : Bool :=
  Arrow.RecursiveSchema.Writer.equalFields (Arrow.RecursiveSchema.Writer.equalFieldFor depth)
    left.fields right.fields

abbrev equal := equalFor (A := Arrow.RecursiveSchema.Wire.Kind)

/-- Obtain the leaf plans from the existing compiler on actual schema-only
Parquet bytes. Those same planned schema entries are used in the final footer. -/
def emit (limits : Limits) (schema : Arrow.RecursiveSchema.Schema) :
    Except Error (Checked limits) := do
  let declared ← plan limits schema
  let envelope ← wrap limits .empty declared []
  let source ← (Repeated.openFile limits.snapshot envelope.bytes).mapError .openReadback
  if equal limits.snapshot.maxSchemaDepth schema source.schema.arrow &&
      decide (source.snapshot.footer = envelope.footer ∧ source.snapshot.metadata = metadata declared [] ∧
        source.snapshot.groupCount = 0) then
    return ⟨declared, envelope, source⟩
  else throw .readbackMismatch

structure Wire (limits : Limits) (schema : Arrow.RecursiveSchema.Schema)
    (output : Checked limits) : Prop where
  planned : plan limits schema = .ok output.plan
  framed : wrap limits .empty output.plan [] = .ok output.envelope
  opened : Repeated.openFile limits.snapshot output.envelope.bytes = .ok output.source
  declaration : output.source.schema.arrow = schema
  footer : output.source.snapshot.footer = output.envelope.footer
  metadata : output.source.snapshot.metadata = metadata output.plan []
  groups : output.source.snapshot.groupCount = 0

end

end Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Writer.Schema
