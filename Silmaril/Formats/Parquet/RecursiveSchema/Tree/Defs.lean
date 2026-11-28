module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Defs

/-! Checked canonical LIST and Struct trees with signed leaves. Physical
ordinals identify declarations, including the wrappers omitted by Arrow. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree

open RecursiveSchema (Location Site Kind)
open Repeated (Absence Boundary Step LeafKind)

@[expose] public section

inductive Ancestor where
  | struct (site : Site)
  | list (site : Site) (wrapper : Location)
  deriving DecidableEq, Repr

def Ancestor.site : Ancestor → Site
  | .struct site | .list site _ => site

def Ancestor.enter (ctx : Repeated.Context) : Ancestor → Repeated.Context
  | .struct site => ctx.enter site
  | .list site wrapper => ctx.enterList site wrapper

def ancestryContext (ancestors : List Ancestor) : Repeated.Context :=
  ancestors.foldl Ancestor.enter {}

/-- Ordered physical ancestry of one signed leaf. Shared sites use original
SchemaElement ordinals as identities, independent of display names. -/
structure LeafPath (K : Type := Kind) where
  site : Site
  kind : K
  ancestors : List Ancestor
  deriving DecidableEq, Repr

def LeafPath.steps {K : Type} (path : LeafPath K) : List Step :=
  ((ancestryContext path.ancestors).enter path.site).steps

def LeafPath.ancestorSteps {K : Type} (path : LeafPath K) (count : Nat) : List Step :=
  (ancestryContext (path.ancestors.take count)).steps

/-- An index is the original definition level that stops at the optional site. -/
def LeafPath.nullable {K : Type} (path : LeafPath K) : List (Location × Absence × Nat) :=
  path.steps.zipIdx.filterMap fun
    | (.optional site role, level) => some (site, role, level)
    | (.emptyList .., _) => none

/-- The outermost boundary has repetition level one. Its empty level
comes from the corresponding definition step. -/
def LeafPath.repeated {K : Type} (path : LeafPath K) : List Boundary :=
  path.steps.zipIdx.filterMap fun
    | (.emptyList outer wrapper, level) => some ⟨outer, wrapper, level⟩
    | (.optional .., _) => none

def LeafPath.maxDefinition {K : Type} (path : LeafPath K) : Nat := path.steps.length
def LeafPath.maxRepetition {K : Type} (path : LeafPath K) : Nat := path.repeated.length

structure LeafPlan (K : Type := Kind) where
  column : Nat
  path : LeafPath K
  deriving DecidableEq, Repr

inductive Declaration (K : Type := Kind) where
  | ancestor (value : Ancestor)
  | wrapper (location : Location)
  | leaf (site : Site) (kind : K)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Declaration.signed (site : Site) (kind : Kind) : Declaration := .leaf site kind

structure Node (K : Type := Kind) where
  declaration : Declaration K
  ancestors : List Ancestor
  deriving DecidableEq, Repr

def Node.location {K : Type} (node : Node K) : Location :=
  match node.declaration with
  | .ancestor value => value.site.location
  | .wrapper location => location
  | .leaf site _ => site.location

def Node.leaf? {K : Type} (node : Node K) : Option (LeafPath K) :=
  match node.declaration with
  | .leaf site kind => some ⟨site, kind, node.ancestors⟩
  | _ => none

def Node.physical {K : Type} [LeafKind K] (node : Node K) : Option Footer.PhysicalType :=
  node.leaf?.map (fun leaf => LeafKind.physical leaf.kind)

def nodes {K : Type} (ancestors : List Ancestor) : Repeated.Field K → List (Node K)
  | .group site children =>
    let here := Ancestor.struct site
    ⟨.ancestor here, ancestors⟩ :: children.flatMap (nodes (ancestors ++ [here]))
  | .list site wrapper element =>
    let here := Ancestor.list site wrapper
    let below := ancestors ++ [here]
    ⟨.ancestor here, ancestors⟩ :: ⟨.wrapper wrapper, below⟩ :: nodes below element
  | .leaf leaf => [⟨.leaf leaf.site leaf.kind, ancestors⟩]

def columns {K : Type} (original : List (Node K)) : List (LeafPlan K) :=
  (original.filterMap Node.leaf?).zipIdx.map fun (path, column) => ⟨column, path⟩

structure Compiled (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) (K : Type := Kind) [LeafKind K] where
  schema : Repeated.Compiled limits snapshot true K
  declarations : List (Node K)
  leaves : Array (LeafPlan K)
  preorder : declarations = schema.fields.flatMap (nodes [])
  ordered : leaves = (columns declarations).toArray

def Compiled.arrow {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} (compiled : Compiled limits snapshot) :
    Arrow.RecursiveSchema.Schema := compiled.schema.arrow

structure Source (limits : Snapshot.Limits) (bytes : Bytes) (K : Type := Kind) [LeafKind K] where
  snapshot : Snapshot.Checked
  schema : Compiled limits snapshot K
  original : Snapshot.checkRecursive limits bytes = .ok snapshot

end

public def compileFor (K : Type) [LeafKind K] (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) :
    Except Repeated.Error (Compiled limits snapshot K) := do
  let schema ← Repeated.compileFor K limits snapshot true
  let declarations := schema.fields.flatMap (nodes [])
  return ⟨schema, declarations, (columns declarations).toArray, rfl, rfl⟩

public def compile (limits : Snapshot.Limits) (snapshot : Snapshot.Checked) :
    Except Repeated.Error (Compiled limits snapshot) :=
  compileFor Kind limits snapshot

public def openFileFor (K : Type) [LeafKind K] (limits : Snapshot.Limits) (bytes : Bytes) :
    Except Repeated.Error (Source limits bytes K) := do
  match original : Snapshot.checkRecursive limits bytes with
  | .error (.original cause) => throw (.original (.snapshot cause))
  | .error (.pageLess cause) => throw (.pageLess cause)
  | .ok snapshot => return ⟨snapshot, ← compileFor K limits snapshot, original⟩

public def openFile (limits : Snapshot.Limits) (bytes : Bytes) : Except Repeated.Error (Source limits bytes) :=
  openFileFor Kind limits bytes

end Silmaril.Formats.Parquet.RecursiveSchema.Tree
