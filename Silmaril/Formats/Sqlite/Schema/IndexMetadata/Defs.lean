module

public import Silmaril.Formats.Sqlite.Defs
public import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Thms

/-! Geometry-independent secondary index metadata from a single SQLite
snapshot. The inputs are decoded catalog and PRAGMA result fields. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.IndexMetadata

open Silmaril.SQLite.Relational.Resolved

/-- Keep the raw values, including NULL SQL and unsupported term codes.
The caller tags PRAGMA results with the owner and index queried. -/
structure Observation where
  /-- sqlite_schema: type, name, tbl_name, rootpage, sql. -/
  catalog : List Value
  /-- owner, index_list.name, unique, origin, partial. -/
  summary : List Value
  /-- index name, index_xinfo.seqno, cid, name, desc, coll, key (in seqno order). -/
  terms : List (List Value)
  deriving DecidableEq

inductive Origin where
  | created (name : String) (kind : Uniqueness) (unparsedSQL : String)
  | automaticUnique (slot : Nat)
  deriving DecidableEq, Repr

def Origin.sql? : Origin → Option String
  | .created _ _ sql => some sql
  | .automaticUnique _ => none

def Origin.tag : Origin → String
  | .created .. => "c"
  | .automaticUnique _ => "u"

def Origin.uniqueness : Origin → Uniqueness
  | .created _ kind _ => kind
  | .automaticUnique _ => .unique

variable {L : Language} {n : Nat}

def columnTerm (term : Ordered (Fin n)) : Ordered (Term L n) :=
  ⟨.column term.value, term.collation, term.direction⟩

def Origin.index (origin : Origin) (key : ColumnKey n) : Index L n :=
  match origin with
  | .created name kind _ =>
    .created ⟨name, kind, ⟨columnTerm key.first, key.rest.map columnTerm⟩, none⟩
  | .automaticUnique slot => .unique ⟨slot, key⟩

def flag (b : Bool) : Value := .integer (if b then 1 else 0)

def termRow (t : Table L) (name : String) (seqno : Nat) (term : Ordered (Fin t.width)) :
    List Value :=
  [.text name, .integer (Int64.ofNat seqno), .integer (Int64.ofNat term.value.val),
   .text (t.column term.value).name, flag (term.direction == .desc), .text term.collation, .integer 1]

/-- Auxiliary field. It does not contribute a declared key term. -/
def rowidRow (name : String) (seqno : Nat) : List Value :=
  [.text name, .integer (Int64.ofNat seqno), .integer (-1), .null, .integer 0,
   .text "BINARY", .integer 0]

/-- Independent of term extraction. SQL text is carried through verbatim. -/
def describe (t : Table L) (origin : Origin) (root : Int64) (key : ColumnKey t.width) :
    Observation :=
  let idx : Index L t.width := origin.index key
  let name := idx.name t.name
  let decl := t.indexDecl idx
  { catalog := [.text idx.entryKind.typeName, .text name, .text t.name, .integer root,
      (origin.sql?.map Value.text).getD .null]
    summary := [.text t.name, .text name, flag decl.unique, .text origin.tag, flag decl.predicate.isSome]
    terms := (key.columns.zipIdx.map fun (term, i) => termRow t name i term) ++
      [rowidRow name key.columns.length] }

/-- Evidence for a single full, column-only secondary index. The source
of truth for terms is SQLite introspection. No judgment about SQL parsing. -/
structure Binding (t : Table L) (obs : Observation) where
  origin : Origin
  root : Int64
  key : ColumnKey t.width
  rowidTree : t.layout.tree = .table
  userRoot : root.toInt > 1
  faithful : describe t origin root key = obs

def Binding.index {t : Table L} {obs : Observation} (b : Binding t obs) : Index L t.width :=
  b.origin.index b.key

/-- Candidate only. Exact re-description checks the autoindex spelling
against the owner, including the one-based ordinal and SQL NULL. -/
def origin? (name : String) (unique : Int64) (tag : String) (sql : Value) : Option Origin := do
  match tag, sql with
  | "c", .text ddl =>
    guard (!reserved name && !ddl.isEmpty)
    return .created name (if unique == 1 then .unique else .nonunique) ddl
  | "u", .null =>
    let suffix ← (name.splitOn "_").getLast?
    let ordinal ← suffix.toNat?
    guard (ordinal > 0)
    return .automaticUnique (ordinal - 1)
  | _, _ => none

/-- Candidate only. The description check also covers names, seqno, flags and locator. -/
def term? (n : Nat) (fields : List Value) : Option (Ordered (Fin n)) := do
  let [_, _, .integer cid, _, .integer descending, .text coll, _] := fields | none
  guard (cid.toInt ≥ 0)
  let i := cid.toInt.toNat
  if h : i < n then
    return ⟨⟨i, h⟩, coll, if descending == 1 then .desc else .asc⟩
  else none

/-- Resolve only if every field, including the final locator, is accounted
for. Negative cids cannot be used as column positions. -/
def resolve? (t : Table L) (obs : Observation) : Option (Binding t obs) := do
  let [_, .text name, _, .integer root, sql] := obs.catalog | none
  let [_, _, .integer u, .text tag, _] := obs.summary | none
  let origin ← origin? name u tag sql
  let first :: rest ← obs.terms.dropLast.mapM (term? t.width) | none
  let key : ColumnKey t.width := ⟨first, rest⟩
  if h : t.layout.tree = .table ∧ root.toInt > 1 ∧ describe t origin root key = obs then
    return ⟨origin, root, key, h.1, h.2.1, h.2.2⟩
  else none

end Silmaril.Formats.Sqlite.Schema.IndexMetadata
