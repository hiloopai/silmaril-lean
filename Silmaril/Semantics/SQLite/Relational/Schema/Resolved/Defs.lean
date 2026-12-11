module

public import Silmaril.Semantics.SQLite.Relational.Schema.SqlValue
public import Silmaril.Semantics.SQLite.Relational.Catalog.Thms

/-! Resolved declarations in one SQLite database. See the adjacent coverage matrix
for the boundary between structural well-formedness and SQL admission. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved

/-- An AST adapter supplies closed syntax. The parameter of `expr` and `step`
is the type of local references. `inputs` must include every local read. -/
structure Language where
  expr : Type → Type
  inputs : {Ref : Type} → expr Ref → List Ref
  query : Type
  arity : query → Nat
  step : Type → Type

variable {L : Language} {n : Nat}

inductive Direction where
  | asc | desc
  deriving DecidableEq, Repr

/-- Effective comparison metadata, after resolving COLLATE and schema format. -/
structure Ordered (α : Type) where
  value : α
  collation : String := "binary"
  direction : Direction := .asc
  deriving DecidableEq, Repr

abbrev ColumnKey (n : Nat) := Key (Ordered (Fin n))

def ColumnKey.positions (k : ColumnKey n) : Key (Fin n) :=
  ⟨k.first.value, k.rest.map (·.value)⟩

/-- A persistent constraint index after SQLite coalesces redundant declarations. -/
structure ConstraintIndex (n : Nat) where
  /-- Zero-based slot. Gaps are possible, e.g. a reserved WITHOUT ROWID PK. -/
  slot : Nat
  key : ColumnKey n

def ConstraintIndex.name (idx : ConstraintIndex n) (owner : String) : String :=
  "sqlite_autoindex_" ++ owner ++ "_" ++ toString (idx.slot + 1)

inductive Allocation where
  | ordinary | autoincrement

/-- Only the indexed rowid primary key has a separate catalog entry. -/
inductive Layout (n : Nat) where
  | rowid (primary : Option (ConstraintIndex n))
  | alias (column : Fin n) (allocation : Allocation)
  | withoutRowid (primary : ColumnKey n)

def Layout.organization : Layout n → TableOrganization (Fin n)
  | .rowid _ => .rowid none
  | .alias i _ => .rowid (some i)
  | .withoutRowid _ => .withoutRowid

inductive Source (L : Language) (n : Nat) where
  | supplied (defaultValue : Option (L.expr Empty))
  | generated (storage : GeneratedStorage) (expression : L.expr (Fin n))

def Source.generation : Source L n → Option (Generation (L.expr (Fin n)) (Fin n))
  | .supplied _ => none
  | .generated s e => some ⟨s, e, L.inputs e⟩

/-- Local reads used for generation, excluding defaults. -/
def Source.dependencies : Source L n → List (Fin n)
  | .supplied _ => []
  | .generated _ e => L.inputs e

/-- A topological rank is independent of declaration order. -/
inductive Source.Ranked (rank : Fin n → Nat) (i : Fin n) : Source L n → Prop where
  | supplied (d) : Ranked rank i (.supplied d)
  | generated (s e) (lower : ∀ j ∈ L.inputs e, rank j < rank i) :
      Ranked rank i (.generated s e)

inductive Term (L : Language) (n : Nat) where
  | column (i : Fin n)
  | expression (e : L.expr (Fin n))

def Term.asColumn? (term : Ordered (Term L n)) : Option (Ordered (Fin n)) :=
  match term.value with
  | .column i => some ⟨i, term.collation, term.direction⟩
  | .expression _ => none

inductive Uniqueness where
  | unique | nonunique
  deriving DecidableEq, Repr

structure CreatedIndex (L : Language) (n : Nat) where
  name : String
  uniqueness : Uniqueness
  terms : Key (Ordered (Term L n))
  predicate : Option (L.expr (Fin n)) := none

/-- Persistent secondary trees only. Planner-created transient indexes have no DDL. -/
inductive Index (L : Language) (n : Nat) where
  | created (index : CreatedIndex L n)
  | primary (index : ConstraintIndex n)
  | unique (index : ConstraintIndex n)

def Index.name (owner : String) : Index L n → String
  | .created idx => idx.name
  | .primary idx | .unique idx => idx.name owner

/-- Candidate for named-column parent lookup. Matching columns, permutations
and agreement with declared collations remain obligations of the FK resolver. -/
def Index.uniqueColumnKey? : Index L n → Option (ColumnKey n)
  | .primary idx | .unique idx => some idx.key
  | .created ⟨_, .unique, terms, none⟩ => do
      return ⟨← Term.asColumn? terms.first, ← terms.rest.mapM Term.asColumn?⟩
  | .created _ => none

structure Table (L : Language) where
  name : String
  mode : TypingMode
  width : Nat
  column : Fin width → Column Affinity mode
  source : Fin width → Source L width
  layout : Layout width
  uniqueKeys : List (ConstraintIndex width) := []
  created : List (CreatedIndex L width) := []
  checks : List (L.expr (Fin width)) := []

def Table.collation (t : Table L) (i : Fin t.width) : String :=
  (t.column i).collation.getD "binary"

def Table.primaryKey? (t : Table L) : Option (ColumnKey t.width) :=
  match t.layout with
  | .rowid pk => pk.map (·.key)
  | .alias i _ => some ⟨⟨i, t.collation i, .asc⟩, []⟩
  | .withoutRowid pk => some pk

def Table.indexes (t : Table L) : List (Index L t.width) :=
  let primary := match t.layout with
    | .rowid (some idx) => [Index.primary idx]
    | _ => []
  primary ++ t.uniqueKeys.map Index.unique ++ t.created.map Index.created

/-- Forget origin and resolve positional terms back to D2 names. -/
def Table.indexDecl (t : Table L) (idx : Index L t.width) : IndexDecl (L.expr (Fin t.width)) :=
  let column := fun i => IndexTerm.column (t.column i).name
  match idx with
  | .created c =>
    let terms := c.terms.columns.map fun k =>
      let term := match k.value with
        | .column i => column i
        | .expression e => .expression e
      IndexColumn.mk term (some k.collation) (k.direction == .desc)
    ⟨t.name, terms, c.uniqueness == .unique, c.predicate⟩
  | .primary c | .unique c =>
    let terms := c.key.columns.map fun k =>
      IndexColumn.mk (column k.value) (some k.collation) (k.direction == .desc)
    ⟨t.name, terms, true, none⟩

/-- Ordinary declarations carry derived affinity in D2. Rule out inconsistent caches. -/
def TypeValid {m : TypingMode} : DeclaredColumnType Affinity m → Prop
  | .dynamic decl a => a = Affinity.ofDeclaredType decl
  | .dynamicAny | .strict _ => True

def Table.supplied (t : Table L) (i : Fin t.width) : Prop :=
  (t.source i).generation = none

/-- A single INTEGER rowid PK with a separate index is the inline DESC exception
(in the modern schema-format profile). Its syntactic origin is checked upstream. -/
inductive Layout.Valid (t : Table L) : Layout t.width → Prop where
  | hidden : Valid t (.rowid none)
  | indexed (idx : ConstraintIndex t.width)
      (ordinary : ∀ i ∈ idx.key.positions.columns, t.supplied i)
      (exception : idx.key.rest = [] → (t.column idx.key.first.value).type.canAliasRowId = true →
        idx.key.first.direction = .desc) : Valid t (.rowid (some idx))
  | alias (i a) (ordinary : t.supplied i) (integer : (t.column i).type.canAliasRowId = true) :
      Valid t (.alias i a)
  | clustered (pk : ColumnKey t.width) (ordinary : ∀ i ∈ pk.positions.columns, t.supplied i) :
      Valid t (.withoutRowid pk)

/-- ASCII folding on decoded, NUL-free names, as in Integrity.nameKey. -/
def nameKey (name : String) : List Char :=
  name.toList.map Char.toLower

structure Table.WF (t : Table L) : Prop where
  names : Function.Injective (fun i => nameKey (t.column i).name)
  types : ∀ i, TypeValid (t.column i).type
  supplied : ∃ i, t.supplied i
  ranked : ∃ rank, ∀ i, (t.source i).Ranked rank i
  layout : t.layout.Valid t

/-- Direct dependency, oriented from a prerequisite to a generated column. -/
def Table.depends (t : Table L) (input output : Fin t.width) : Prop :=
  input ∈ (t.source output).dependencies

/-! ## Resolved relations and trigger programs -/

inductive OutputNames where
  | declared | inferred

/-- Compound SELECTs may have indeterminate affinity. A resolved expression
with no affinity is also distinct from one with BLOB affinity. -/
inductive OutputAffinity where
  | absent | known (affinity : Affinity) | indeterminate

structure OutputColumn where
  name : String
  affinity : OutputAffinity
  collation : Option String := none

structure View (L : Language) where
  name : String
  query : L.query
  naming : OutputNames
  output : List OutputColumn

inductive Visibility where
  | visible | hidden

/-- Arguments are individual module-owned token spans. Missing metadata means
the module's column declaration is unavailable. No callbacks are implied. -/
structure VirtualTable where
  name : String
  moduleName : String
  arguments : List String
  columns : Option (List (OutputColumn × Visibility))

inductive Internal where
  | sequence | stat1 | stat4 | other (name : String)

def Internal.name : Internal → String
  | .sequence => "sqlite_sequence"
  | .stat1 => "sqlite_stat1"
  | .stat4 => "sqlite_stat4"
  | .other s => s

inductive Role (virtualCount : Nat) where
  | ordinary
  | shadow (owner : Fin virtualCount)
  | internal (kind : Internal)

/-- Only persisted ordinary, shadow and internal tables have a layout.
The implicit schema table on page 1 is external to this list. -/
structure Relations (L : Language) where
  virtuals : List VirtualTable := []
  tables : List (Table L × Role virtuals.length) := []
  views : List (View L) := []

/-- Ordinary row triggers address tables, INSTEAD OF triggers address views.
Virtual tables cannot be targets. -/
inductive Target (r : Relations L) where
  | before (table : Fin r.tables.length)
  | after (table : Fin r.tables.length)
  | insteadOf (view : Fin r.views.length)

variable {r : Relations L}

def Target.name : Target r → String
  | .before i | .after i => r.tables[i].1.name
  | .insteadOf i => r.views[i].name

def Target.width : Target r → Nat
  | .before i | .after i => r.tables[i].1.width
  | .insteadOf i => r.views[i].output.length

def Target.timing : Target r → TriggerTiming
  | .before _ => .before
  | .after _ => .after
  | .insteadOf _ => .insteadOf

/-- Only these pseudo-rows are in scope. UPDATE OF retains the spelling list,
including unknown names as allowed by SQLite. -/
inductive Image : TriggerEvent → Type where
  | insertNew : Image .insert
  | deleteOld : Image .delete
  | updateOld {cols} : Image (.update cols)
  | updateNew {cols} : Image (.update cols)

abbrev TriggerRef (target : Target r) (event : TriggerEvent) :=
  Image event × Fin target.width

structure Trigger (r : Relations L) where
  name : String
  target : Target r
  event : TriggerEvent
  guard : Option (L.expr (TriggerRef target event)) := none
  first : L.step (TriggerRef target event)
  rest : List (L.step (TriggerRef target event)) := []

structure Schema (L : Language) where
  relations : Relations L
  triggers : List (Trigger relations) := []

/-! ## Expectations for sqlite_schema and its tree roots -/

inductive TreeKind where
  | table | index
  deriving DecidableEq, Repr

def Layout.tree : Layout n → TreeKind
  | .rowid _ | .alias .. => .table
  | .withoutRowid _ => .index

inductive EntryKind where
  | table (root : TreeKind)
  | virtualTable | createdIndex | constraintIndex | view | trigger
  deriving DecidableEq, Repr

def EntryKind.typeName : EntryKind → String
  | .table _ | .virtualTable => "table"
  | .createdIndex | .constraintIndex => "index"
  | .view => "view"
  | .trigger => "trigger"

def EntryKind.tree? : EntryKind → Option TreeKind
  | .table t => some t
  | .createdIndex | .constraintIndex => some .index
  | .virtualTable | .view | .trigger => none

/-- SQL and page fields after record decoding. Page family, bounds, ownership,
and agreement with the parsed DDL need independent evidence. -/
def EntryKind.fieldsFit (kind : EntryKind) (root : Option Nat) (sql : Option String) : Bool :=
  (if kind.tree?.isSome then root.getD 0 > 1 else root.getD 0 == 0) &&
    (sql.isNone == (kind == .constraintIndex))

structure Entry where
  kind : EntryKind
  name : String
  tableName : String
  deriving DecidableEq, Repr

def Index.entryKind : Index L n → EntryKind
  | .created _ => .createdIndex
  | .unique _ | .primary _ => .constraintIndex

def Table.entries (t : Table L) : List Entry :=
  ⟨.table t.layout.tree, t.name, t.name⟩ ::
    t.indexes.map fun idx => ⟨idx.entryKind, idx.name t.name, t.name⟩

/-- The shared table/view/index namespace. Catalog row order is unspecified. -/
def Relations.entries (rs : Relations L) : List Entry :=
  rs.tables.flatMap (fun t => t.1.entries) ++
    rs.virtuals.map (fun v => ⟨.virtualTable, v.name, v.name⟩) ++
    rs.views.map (fun v => ⟨.view, v.name, v.name⟩)

def Schema.entries (s : Schema L) : List Entry :=
  s.relations.entries ++ s.triggers.map fun tr => ⟨.trigger, tr.name, tr.target.name⟩

def OutputValid (cols : List OutputColumn) : Prop :=
  cols ≠ [] ∧ (cols.map fun c => nameKey c.name).Nodup

/-- Arity after expanding stars and resolving the query. -/
structure View.WF (v : View L) : Prop where
  output : OutputValid v.output
  width : v.output.length = L.arity v.query

def reserved (name : String) : Bool :=
  decide ("sqlite_".toList <+: nameKey name)

def Role.nameValid {count : Nat} (name : String) : Role count → Prop
  | .ordinary | .shadow _ => reserved name = false
  | .internal k => reserved name = true ∧ name = k.name

/-- Single-database structural checks. Extension contracts, SQL legality and
runtime support are separate. Names use ASCII folding as in D1. -/
structure Schema.WF (s : Schema L) : Prop where
  tables : ∀ t ∈ s.relations.tables, t.1.WF
  roles : ∀ t ∈ s.relations.tables, t.2.nameValid t.1.name
  createdNames : ∀ t ∈ s.relations.tables, ∀ idx ∈ t.1.created, reserved idx.name = false
  views : ∀ v ∈ s.relations.views, reserved v.name = false ∧ v.WF
  virtuals : ∀ v ∈ s.relations.virtuals, reserved v.name = false ∧
    ∀ cols ∈ v.columns, OutputValid (cols.map Prod.fst)
  triggerNames : ∀ tr ∈ s.triggers, reserved tr.name = false ∧ reserved tr.target.name = false
  names : (nameKey "sqlite_schema" :: nameKey "sqlite_master" ::
    s.relations.entries.map (fun e => nameKey e.name)).Nodup
  triggers : (s.triggers.map fun tr => nameKey tr.name).Nodup

end Silmaril.SQLite.Relational.Resolved
