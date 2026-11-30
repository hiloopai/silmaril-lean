module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Defs

/-! Bind a selected primitive leaf to its original positional path and canonical LIST
and Struct ancestry in a checked footer. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf

open RecursiveSchema (Location Site Entry Unannotated RepetitionWire)
open Repeated (Step ListOuter Wrapper wrapperAt)

@[expose] public section

abbrev Path := List (Nat × String)

def physicalPaths (depth : Nat) (schema : List Footer.SchemaElement) :
    Except Footer.ValidationError (List (Path × Footer.PhysicalType)) :=
  Footer.schemaLeavesWith Prod.mk depth schema

structure Plan where
  site : Site
  steps : List Step
  deriving DecidableEq, Repr

def Plan.maxDefinition (plan : Plan) : Nat := plan.steps.length

def Plan.wrappers (plan : Plan) : List Nat :=
  plan.steps.zipIdx.filterMap fun (step, level) =>
    if step.wrapper?.isSome then some level else none

def Plan.maxRepetition (plan : Plan) : Nat := plan.wrappers.length

inductive Error where
  | openError (original : Snapshot.RecursiveError)
  | footer (original : Footer.NestedLeaf.Error)
  | schema (original : Footer.ValidationError)
  | column (ordinal : Nat)
  | physical (ordinal : Nat) (actual : Footer.PhysicalType)
  | extent
  | item (ordinal : Nat)
  | annotation (site : Location)
  | listAnnotation (site : Location) (original : ListFile.OpenError)
  | repetition (site : Location) (actual : Option Footer.Repetition)
  | shape (site : Location)
  | wrapper (site : Location)
  deriving DecidableEq, Repr

def At (original : Array Entry) (position : Nat × String) (entry : Entry) : Prop :=
  original[position.1]? = some entry ∧ entry.1.name = position.2

def makePlan (context : Repeated.Context) (ordinal : Nat) (entry : Entry) (nullable : Bool) : Plan :=
  let site := context.site ordinal entry.1.name nullable
  ⟨site, (context.enter site).steps⟩

/-- Each path step is tied to its original footer item. The repeated
wrapper uses the same canonical grammar and definition transition as Tree. -/
inductive PathWire (physical : Footer.PhysicalType) (reader : ThriftCompact.Traversal.Reader) (original : Array Entry) :
    Repeated.Context → Path → Plan → Prop where
  | leaf {ctx position entry nullable} :
      At original position entry → RepetitionWire entry nullable → Unannotated entry →
      entry.1.physicalType = some physical → entry.1.typeLength = none →
      entry.1.numChildren.getD 0 = 0 →
      PathWire physical reader original ctx [position] (makePlan ctx position.1 entry nullable)
  | group {ctx position entry nullable path plan} :
      At original position entry → RepetitionWire entry nullable → Unannotated entry →
      entry.1.physicalType = none → entry.1.typeLength = none → 0 < entry.1.numChildren.getD 0 →
      PathWire physical reader original (ctx.enter (ctx.site position.1 entry.1.name nullable)) path plan →
      PathWire physical reader original ctx (position :: path) plan
  | list {ctx position entry nullable wrapperPosition wrapper path plan} :
      At original position entry → RepetitionWire entry nullable → ListOuter entry →
      ListFile.checkList reader entry.2 = .ok () →
      At original wrapperPosition wrapper → wrapperPosition.1 = position.1 + 1 → Wrapper wrapper →
      PathWire physical reader original
        (ctx.enterList (ctx.site position.1 entry.1.name nullable)
          (wrapperAt (ctx.site position.1 entry.1.name nullable) position.1 wrapper)) path plan →
      PathWire physical reader original ctx (position :: wrapperPosition :: path) plan

structure Binding (physical : Footer.PhysicalType) (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) (column : Nat) where
  plan : Plan
  path : Path
  paths : List (Path × Footer.PhysicalType)
  container : ThriftCompact.Traversal.Field
  items : List Footer.ColumnOrder.Item
  depth : physicalPaths limits.maxSchemaDepth snapshot.metadata.schema = .ok paths
  columnAt : paths[column]? = some (path, physical)
  readItems : Footer.NestedLeaf.readItems limits.footer snapshot = .ok (container, items)
  extent : items.length = snapshot.metadata.schema.length
  root : ∃ entry, (entries snapshot items)[0]? = some entry ∧ Unannotated entry
  original : PathWire physical (Footer.ColumnOrder.footerReader limits.footer snapshot) (entries snapshot items) {} path plan
  exactPath : plan.site.location.path = path.map Prod.snd

structure Source (physical : Footer.PhysicalType) (limits : Snapshot.Limits) (bytes : Bytes) (column : Nat) where
  snapshot : Snapshot.Checked
  checked : Snapshot.checkRecursive limits bytes = .ok snapshot
  binding : Binding physical limits snapshot column

end

private def require (condition : Prop) [Decidable condition] (error : Error) :
    Except Error (PLift condition) :=
  if valid : condition then .ok ⟨valid⟩ else .error error

private def itemAt (original : Array Entry) (position : Nat × String) :
    Except Error {entry // At original position entry} := do
  match found : original[position.1]? with
  | none => throw (.item position.1)
  | some entry =>
    let ⟨name⟩ ← require (entry.1.name = position.2) (.item position.1)
    return ⟨entry, found, name⟩

private def repetitionAt (entry : Entry) (site : Location) :
    Except Error {nullable // RepetitionWire entry nullable} :=
  match found : entry.1.repetition with
  | some .required => .ok ⟨false, found⟩
  | some .optional => .ok ⟨true, found⟩
  | actual => .error (.repetition site actual)

private def compilePath (physical : Footer.PhysicalType) (reader : ThriftCompact.Traversal.Reader) (original : Array Entry) :
    (path : Path) → (ctx : Repeated.Context) → Except Error {plan // PathWire physical reader original ctx path plan}
  | [], _ => .error .extent
  | [position], ctx => do
    let ⟨entry, found⟩ ← itemAt original position
    let location : Location := ⟨position.1, ctx.path ++ [entry.1.name]⟩
    let ⟨nullable, repetition⟩ ← repetitionAt entry location
    let ⟨annotation⟩ ← require (Unannotated entry) (.annotation location)
    let ⟨physicalType⟩ ← require (entry.1.physicalType = some physical) (.shape location)
    let ⟨length⟩ ← require (entry.1.typeLength = none) (.shape location)
    let ⟨children⟩ ← require (entry.1.numChildren.getD 0 = 0) (.shape location)
    return ⟨makePlan ctx position.1 entry nullable, .leaf found repetition annotation physicalType length children⟩
  | position :: next :: tail, ctx => do
    let ⟨entry, found⟩ ← itemAt original position
    let location : Location := ⟨position.1, ctx.path ++ [entry.1.name]⟩
    let ⟨nullable, repetition⟩ ← repetitionAt entry location
    let site := ctx.site position.1 entry.1.name nullable
    if annotation : Unannotated entry then
      let ⟨physicalType⟩ ← require (entry.1.physicalType = none) (.shape location)
      let ⟨length⟩ ← require (entry.1.typeLength = none) (.shape location)
      let ⟨children⟩ ← require (0 < entry.1.numChildren.getD 0) (.shape location)
      let ⟨plan, wire⟩ ← compilePath physical reader original (next :: tail) (ctx.enter site)
      return ⟨plan, .group found repetition annotation physicalType length children wire⟩
    else
      let ⟨shape⟩ ← require (ListOuter entry) (.shape location)
      match annotated : ListFile.checkList reader entry.2 with
      | .error cause => throw (.listAnnotation location cause)
      | .ok () =>
        let ⟨wrapper, originalWrapper⟩ ← itemAt original next
        let ⟨ordinal⟩ ← require (next.1 = position.1 + 1) (.wrapper location)
        let ⟨canonical⟩ ← require (Wrapper wrapper) (.wrapper location)
        let ⟨plan, wire⟩ ← compilePath physical reader original tail (ctx.enterList site (wrapperAt site position.1 wrapper))
        return ⟨plan, .list found repetition shape annotated originalWrapper ordinal canonical wire⟩

public def bind (physical : Footer.PhysicalType) (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) (column : Nat) :
    Except Error (Binding physical limits snapshot column) := do
  match listed : physicalPaths limits.maxSchemaDepth snapshot.metadata.schema with
  | .error cause => throw (.schema cause)
  | .ok paths =>
    match selected : paths[column]? with
    | none => throw (.column column)
    | some (path, actual) =>
      let ⟨same⟩ ← require (actual = physical) (.physical column actual)
      match itemsRead : Footer.NestedLeaf.readItems limits.footer snapshot with
      | .error cause => throw (.footer cause)
      | .ok (container, items) =>
        let ⟨extent⟩ ← require (items.length = snapshot.metadata.schema.length) .extent
        let original := entries snapshot items
        let reader := Footer.ColumnOrder.footerReader limits.footer snapshot
        match rootAt : original[0]? with
        | none => throw (.item 0)
        | some root =>
          let ⟨annotation⟩ ← require (Unannotated root) (.annotation ⟨0, []⟩)
          let ⟨plan, wire⟩ ← compilePath physical reader original path {}
          let ⟨exactPath⟩ ← require (plan.site.location.path = path.map Prod.snd) .extent
          return ⟨plan, path, paths, container, items, listed, same ▸ selected, itemsRead, extent,
            ⟨root, rootAt, annotation⟩, wire, exactPath⟩

public def openFile (physical : Footer.PhysicalType) (limits : Snapshot.Limits) (bytes : Bytes) (column : Nat) :
    Except Error (Source physical limits bytes column) := do
  match checked : Snapshot.checkRecursive limits bytes with
  | .error cause => throw (.openError cause)
  | .ok snapshot => return ⟨snapshot, checked, ← bind physical limits snapshot column⟩

end Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf
