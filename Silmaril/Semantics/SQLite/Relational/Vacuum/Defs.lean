module

public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Abstract VACUUM image relations

This module is deliberately executable-independent.  It models a VACUUM-like
implementation as a relation from one byte snapshot to another, mediated by a
partial denotation `denote : B → Option Db`.  The chosen observation contract is
logical: schema/data equivalence is explicit, implicit-rowid policy is explicit,
and output integrity/fit plus input/output limits are separate predicates.  A
space-compaction obligation is not baked into logical soundness; add it with
`Compacting` or by indexing a contract/profile that includes a size predicate.

The top element for sound VACUUM relations is **not** the universal relation.
It is the image of the observation contract through the partial denotation.  The
complete lattice below is the interval of subrelations of that top sound
relation.

This is the native-coverage seam for arbitrary database images before any
in-place story: a native summary relation should prove inclusion in `TopSound`
and then use `SoundRel.ofSummary`.  This does not assert that the whole SQLite
runtime, shell, pager, or an in-place VACUUM executable is already formalized.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Vacuum

universe u v

/-- Byte-to-byte implementation relation.  For SQLite files instantiate `B` with
bytes, paths-to-bytes snapshots, or a richer filesystem snapshot. -/
abbrev Rel (B : Type u) := B → B → Prop

/-- Observation contract for one decoded database domain.

* `schemaDataEquiv` is the logical schema/data observation.
* `implicitRowids` fixes the policy for SQLite rowids that are not explicitly in
  the user schema.
* `inputWithinLimits` and `outputWithinLimits` are optional host/profile bounds.
* `outputIntegrity` and `outputFits` keep well-formedness and representation-fit
  obligations separate from logical equivalence.
-/
structure Contract (Db : Type v) where
  schemaDataEquiv : Db → Db → Prop
  implicitRowids : Db → Db → Prop := fun _ _ => True
  inputWithinLimits : Db → Prop := fun _ => True
  outputWithinLimits : Db → Prop := fun _ => True
  outputIntegrity : Db → Prop := fun _ => True
  outputFits : Db → Prop := fun _ => True

namespace Contract

variable {Db : Type v}

/-- Decoded input/output databases satisfy the fixed VACUUM observation
contract. -/
def Accepts (contract : Contract Db) (input output : Db) : Prop :=
  contract.inputWithinLimits input ∧
    contract.outputWithinLimits output ∧
    contract.outputIntegrity output ∧
    contract.outputFits output ∧
    contract.schemaDataEquiv input output ∧
    contract.implicitRowids input output

/-- Reflexivity needed for the identity implementation under this contract.
For a contract containing only logical equivalence, this is the usual reflexive
observation property; compaction remains a separate predicate. -/
def Reflexive (contract : Contract Db) : Prop :=
  ∀ db, contract.Accepts db db

/-- One-way preservation of observations along a semantic-domain extension. -/
def Weakens {Db' : Type*} (embed : Db → Db')
    (old : Contract Db) (new : Contract Db') : Prop :=
  ∀ ⦃input output⦄, old.Accepts input output → new.Accepts (embed input) (embed output)

/-- Exact preservation/reflection of observations on embedded old denotations. -/
def ExactOn {Db' : Type*} (embed : Db → Db')
    (old : Contract Db) (new : Contract Db') : Prop :=
  ∀ input output, new.Accepts (embed input) (embed output) ↔ old.Accepts input output

end Contract

variable {B : Type u} {Db : Type v}

/-- The decoded-image relation induced by a database-level relation.  Failed
input or output denotations are outside the relation. -/
def ImageRel (denote : B → Option Db) (dbRel : Db → Db → Prop) : Rel B :=
  fun input output =>
    ∃ inputDb outputDb,
      denote input = some inputDb ∧ denote output = some outputDb ∧ dbRel inputDb outputDb

/-- Observational equivalence under the fixed contract, including limits and
output well-formedness obligations chosen in that contract. -/
def ObsEquiv (contract : Contract Db) : Db → Db → Prop :=
  contract.Accepts

/-- The largest relation that is sound for this denotation and contract.  This
is the top of the sound-relation lattice, not the unconstrained universal
relation on byte snapshots. -/
def TopSound (contract : Contract Db) (denote : B → Option Db) : Rel B :=
  ImageRel denote contract.Accepts

/-- A relation is sound when every byte pair it allows is in `TopSound`. -/
def Sound (contract : Contract Db) (denote : B → Option Db) (rel : Rel B) : Prop :=
  rel ≤ TopSound contract denote

/-- Complete lattice of sound byte relations, ordered by inclusion/refinement.
The carrier is the interval of subrelations of `TopSound`; hence `⊤` is the
sound image relation, not the universal relation. -/
abbrev SoundRel (contract : Contract Db) (denote : B → Option Db) :=
  Set.Iic (TopSound (B := B) contract denote)

/-- Relation refinement inside one semantic fiber: an implementation allows no
more byte/output choices than the specification. -/
def Refines (impl spec : Rel B) : Prop :=
  impl ≤ spec

/-- Domain of a partial relation. -/
def Domain (rel : Rel B) (input : B) : Prop :=
  ∃ output, rel input output

/-- Totality is always stated on an explicit admitted domain. -/
def TotalOn (admitted : B → Prop) (rel : Rel B) : Prop :=
  ∀ input, admitted input → Domain rel input

/-- At most one output per input.  Relations may be nondeterministic or partial;
this predicate is optional. -/
def Deterministic (rel : Rel B) : Prop :=
  ∀ ⦃input output₁ output₂⦄, rel input output₁ → rel input output₂ → output₁ = output₂

/-- Cross-compatibility needed before taking a union of deterministic relations. -/
def Compatible (left right : Rel B) : Prop :=
  ∀ ⦃input output₁ output₂⦄, left input output₁ → right input output₂ → output₁ = output₂

/-- Graph of a partial deterministic implementation. -/
def Graph (impl : B → Option B) : Rel B :=
  fun input output => impl input = some output

/-- Logical identity on an admitted byte domain. -/
def IdentityOn (admitted : B → Prop) : Rel B :=
  fun input output => admitted input ∧ output = input

/-- Separate compaction/space predicate for implementations that promise more
than observational equivalence. -/
def Compacting (compact : B → B → Prop) (rel : Rel B) : Prop :=
  rel ≤ compact

/-- A support/admission gate for source byte snapshots.  Gate widening is a
separate axis from changing the semantic denotation or adding implementation
choices: it only changes which inputs a fixed relation is willing to serve. -/
abbrev Gate (B : Type u) := B → Prop

namespace Gate

/-- `Widens old new` means every input admitted by `old` is admitted by `new`. -/
def Widens (old new : Gate B) : Prop :=
  old ≤ new

/-- Restrict a relation to inputs admitted by a support gate. -/
def restrict (gate : Gate B) (rel : Rel B) : Rel B :=
  fun input output => gate input ∧ rel input output

end Gate

/-- A conditional bridge from a byte-level observation (for example an
integrated read-only `observe` operation) to this decoded-relation lattice.
This is intentionally generic and does not import any concrete operation
profile: callers provide the observation function and a proof that equal or
related observations imply the chosen `Contract` on decoded databases. -/
structure ObservationBridge (contract : Contract Db) (denote : B → Option Db)
    {Obs : Type*} (observe : B → Option Obs) (obsRel : Obs → Obs → Prop) where
  decode : Obs → Db
  denotation : ∀ ⦃bytes obs⦄, observe bytes = some obs → denote bytes = some (decode obs)
  soundObservation : ∀ ⦃inputObs outputObs⦄,
    obsRel inputObs outputObs → contract.Accepts (decode inputObs) (decode outputObs)

/-- Byte relation induced by a read-only byte observation.  It can model an
`observe`/`verifyRebuild` certificate by taking `obsRel` to be equality of the
observed schema/data view, or a weaker checked relation on observations. -/
def ObservationRel {Obs : Type*} (observe : B → Option Obs) (obsRel : Obs → Obs → Prop) : Rel B :=
  fun input output =>
    ∃ inputObs outputObs,
      observe input = some inputObs ∧ observe output = some outputObs ∧ obsRel inputObs outputObs

/-- Kernel of a successful deterministic partial rebuild: two inputs are related
when they produce the same successful output. -/
def FunctionKernel (run : B → Option B) : Rel B :=
  fun left right => ∃ output, Graph run left output ∧ Graph run right output

/-- The broader valid-rebuild relation induced by an arbitrary (possibly
nondeterministic) valid-rebuild relation: two inputs are related when they admit
at least one common valid output. No transitivity is assumed. -/
def CommonOutput (validRebuild : Rel B) : Rel B :=
  fun left right => ∃ output, validRebuild left output ∧ validRebuild right output

/-- Broadest same-database relation on admitted/decoded byte snapshots for a
chosen database equivalence. -/
def SameDatabase (denote : B → Option Db) (dbEquiv : Db → Db → Prop) : Rel B :=
  ImageRel denote dbEquiv

/-- A valid VACUUM relation at this abstraction is simply sound with respect to
the fixed denotation and observation contract.  Executable support gates and
profile restrictions are separate fibers. -/
def ValidVacuum (contract : Contract Db) (denote : B → Option Db) (rel : Rel B) : Prop :=
  Sound contract denote rel

/-- A sufficient, explicit condition for common-output transitivity.  This is
not automatic for arbitrary valid-rebuild relations. -/
def CommonOutputTransitive (validRebuild : Rel B) : Prop :=
  ∀ ⦃a b c out₁ out₂⦄,
    validRebuild a out₁ → validRebuild b out₁ →
    validRebuild b out₂ → validRebuild c out₂ →
    ∃ out, validRebuild a out ∧ validRebuild c out

/-- Completeness condition needed before same-database equivalence can be turned
back into an existential common-output rebuild claim. -/
def CompleteForSameDatabase (validRebuild : Rel B) (denote : B → Option Db)
    (dbEquiv : Db → Db → Prop) : Prop :=
  SameDatabase denote dbEquiv ≤ CommonOutput validRebuild

/-- A reusable record for deterministic partial implementations.  Soundness,
determinism and domain totality are kept orthogonal so callers can widen the
domain or add choices intentionally. -/
structure PartialImpl (contract : Contract Db) (denote : B → Option Db)
    (admitted : B → Prop) where
  run : B → Option B
  sound : Sound contract denote (Graph run)
  totalOn : TotalOn admitted (Graph run)

/-- Data needed to compare an old decoded domain with an enlarged one, keeping
the same byte carrier.  The denotation agreement and contract weakening give
only inclusion of old sound byte pairs into the new top relation; exact
restriction requires the stronger reflection theorem in `Thms`. -/
structure SemanticExtension {OldDb NewDb : Type*} (embed : OldDb → NewDb)
    (oldContract : Contract OldDb) (newContract : Contract NewDb)
    (oldDenote : B → Option OldDb) (newDenote : B → Option NewDb) where
  denotation : ∀ ⦃bytes db⦄, oldDenote bytes = some db → newDenote bytes = some (embed db)
  contract : oldContract.Weakens embed newContract

/-- Byte snapshots whose old and new denotations agree through an embedding. -/
def OldFiber {OldDb NewDb : Type*} (embed : OldDb → NewDb)
    (oldDenote : B → Option OldDb) (newDenote : B → Option NewDb) (bytes : B) : Prop :=
  ∃ db, oldDenote bytes = some db ∧ newDenote bytes = some (embed db)

/-- A concrete/native summary relation becomes a lattice element exactly when
it proves inclusion in the sound image relation.  This is the checked bridge
point for future native VACUUM coverage. -/
def SoundRel.ofSummary (contract : Contract Db) (denote : B → Option Db)
    (summary : Rel B) (proof : summary ≤ TopSound contract denote) : SoundRel contract denote :=
  ⟨summary, proof⟩

/-! ## Compositional logical-table relations -/

/-- A logical catalog-indexed view. Tables are addressed by stable logical
identity (`Name`) and typed schema metadata (`Schema`), not by physical page
number. `Rows schema` can encode a restricted fragment such as a single leaf
rowid table, but that representation predicate is kept separate below. -/
structure LogicalView (Name : Type u) (Schema : Type v) (Rows : Schema → Type*) where
  catalog : Name → Option Schema
  rows : (name : Name) → (schema : Schema) → Rows schema

/-- Per-name schema compatibility. This is the catalog correspondence relation:
same stable logical name, compatible typed metadata. -/
abbrev SchemaRel (Name : Type u) (Schema : Type v) :=
  Name → Schema → Schema → Prop

/-- Dependent per-entry relation family, schema indexed and table-name indexed. -/
abbrev EntryRel (Name : Type u) (Schema : Type v) (Rows : Schema → Type*) :=
  (name : Name) → (inputSchema outputSchema : Schema) →
    Rows inputSchema → Rows outputSchema → Prop

/-- Catalogs correspond exactly by stable logical identity: no missing old table
and no extra new table. Compatible schema metadata is checked per name. -/
def CatalogCompatible {Name : Type u} {Schema : Type v}
    (schemaRel : SchemaRel Name Schema)
    (input output : Name → Option Schema) : Prop :=
  ∀ name, match input name, output name with
    | none, none => True
    | some inputSchema, some outputSchema => schemaRel name inputSchema outputSchema
    | _, _ => False

/-- Side conditions that are global rather than per table. These are abstract on
purpose: a concrete bridge can put coverage/no-extra-tables, live/free/overflow
claim disjointness, index/dependency consistency and metadata consistency here. -/
structure GlobalSide (Name : Type u) (Schema : Type v) (Rows : Schema → Type*) where
  holds : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop := fun _ _ => True

/-- Per-entry obligations induced by the two catalogs. -/
def EntryRelationsHold {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (entryRel : EntryRel Name Schema Rows)
    (input output : LogicalView Name Schema Rows) : Prop :=
  ∀ name inputSchema outputSchema,
    input.catalog name = some inputSchema → output.catalog name = some outputSchema →
      entryRel name inputSchema outputSchema
        (input.rows name inputSchema) (output.rows name outputSchema)

/-- The factored whole-database relation: catalog correspondence, dependent
per-entry relations, and explicit global side conditions. -/
def DecomposedRel {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (schemaRel : SchemaRel Name Schema) (entryRel : EntryRel Name Schema Rows)
    (global : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop)
    (input output : LogicalView Name Schema Rows) : Prop :=
  CatalogCompatible schemaRel input.catalog output.catalog ∧
    EntryRelationsHold entryRel input output ∧
    global input output

/-- Subrelation inclusion for schema metadata correspondence. -/
def SchemaRel.Le {Name : Type u} {Schema : Type v}
    (left right : SchemaRel Name Schema) : Prop :=
  ∀ name inputSchema outputSchema,
    left name inputSchema outputSchema → right name inputSchema outputSchema

/-- Subrelation inclusion for dependent per-entry relations. -/
def EntryRel.Le {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (left right : EntryRel Name Schema Rows) : Prop :=
  ∀ name inputSchema outputSchema inputRows outputRows,
    left name inputSchema outputSchema inputRows outputRows →
      right name inputSchema outputSchema inputRows outputRows

/-- Table-fragment/profile predicate, separate from logical table equality. -/
abbrev TableProfile (Name : Type u) (Schema : Type v) (Rows : Schema → Type*) :=
  (name : Name) → (schema : Schema) → Rows schema → Prop

/-- Input-side profile restriction; output is not required to stay in profile
unless `OutputProfile` is also asserted. -/
def InputProfile {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (profile : TableProfile Name Schema Rows) (db : LogicalView Name Schema Rows) : Prop :=
  ∀ name schema, db.catalog name = some schema → profile name schema (db.rows name schema)

/-- Optional output-side profile restriction. -/
def OutputProfile {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (profile : TableProfile Name Schema Rows) (db : LogicalView Name Schema Rows) : Prop :=
  InputProfile profile db

/-- Restrict only the input side of a logical relation to a fragment/profile. -/
def RestrictInputProfile {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (profile : TableProfile Name Schema Rows)
    (rel : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop) :=
  fun input output => InputProfile profile input ∧ rel input output

/-- Restrict both input and output sides when that is explicitly claimed. -/
def RestrictBothProfiles {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (inputProfile outputProfile : TableProfile Name Schema Rows)
    (rel : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop) :=
  fun input output => InputProfile inputProfile input ∧ OutputProfile outputProfile output ∧ rel input output

/-- Image of a decomposed logical relation through a byte denotation. -/
def DecomposedImageRel {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    (denote : B → Option (LogicalView Name Schema Rows))
    (schemaRel : SchemaRel Name Schema) (entryRel : EntryRel Name Schema Rows)
    (global : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop) : Rel B :=
  ImageRel denote (DecomposedRel schemaRel entryRel global)

/-! ## Executable fibers and simple pure rebuild model -/

/-- Executable outcomes keep successful output, unsupported/refusal, invalid or
corrupt input, and bounded-resource failure in distinct fibers. -/
inductive ExecOutcome (Output Refusal Invalid Limit : Type*) where
  | ok (output : Output)
  | refused (reason : Refusal)
  | invalid (reason : Invalid)
  | limit (reason : Limit)
  deriving Repr

namespace ExecOutcome

variable {Output Refusal Invalid Limit : Type*}

/-- Successful-output fiber of an executable. -/
def SuccessRel (exec : B → ExecOutcome B Refusal Invalid Limit) : Rel B :=
  fun input output => exec input = .ok output

/-- Refusal/unsupported fiber of an executable. -/
def Refuses (exec : B → ExecOutcome B Refusal Invalid Limit) (input : B) : Prop :=
  ∃ reason, exec input = .refused reason

/-- Invalid/corrupt-input fiber of an executable. -/
def InvalidInput (exec : B → ExecOutcome B Refusal Invalid Limit) (input : B) : Prop :=
  ∃ reason, exec input = .invalid reason

/-- Resource/format-limit fiber of an executable. -/
def Limited (exec : B → ExecOutcome B Refusal Invalid Limit) (input : B) : Prop :=
  ∃ reason, exec input = .limit reason

/-- A small reusable theorem target for monadic interpreters: once an existing
VFS/monad contract supplies an evaluator and this equality, success-fiber
refinement reduces to the pure executable's success-fiber refinement.  This is
not a runtime equivalence claim. -/
structure MonadicRealization {B Refusal Invalid Limit : Type}
    (m : Type → Type) [Monad m]
    (runM : B → m (ExecOutcome B Refusal Invalid Limit))
    (eval : {α : Type} → m α → α)
    (exec : B → ExecOutcome B Refusal Invalid Limit) where
  realizes : ∀ input, eval (runM input) = exec input

end ExecOutcome

/-- Fixed parsing context for byte snapshots. -/
structure ParseContext where
  tag : Nat
  deriving DecidableEq, Repr

/-- Schema-level rowid policy made explicit in the abstract model. -/
inductive RowidPolicy where
  | preserveExplicit
  | ignoreImplicit
  deriving DecidableEq, Repr

/-- Minimal schema metadata for the simple abstract database model. -/
structure SimpleSchema where
  name : Nat
  columns : Nat
  withoutRowid : Bool := false
  deriving DecidableEq, Repr

/-- Row with a physical/implicit rowid and payload cells. -/
structure SimpleRow where
  rowid : Nat
  cells : List Nat
  deriving DecidableEq, Repr

/-- Metadata that may change across canonical rebuilds unless the observation
contract chooses to expose it. -/
structure SimpleMetadata where
  schemaCookie : Nat
  rowidPolicy : RowidPolicy
  deriving DecidableEq, Repr

/-- Small executable-independent database representation used for a checked pure
canonical rebuild. -/
structure SimpleDb where
  schema : List SimpleSchema
  rows : List SimpleRow
  metadata : SimpleMetadata
  deriving DecidableEq, Repr

/-- Synthetic byte snapshot: bytes are parsed only under a matching fixed
context tag. -/
structure SimpleBytes where
  contextTag : Nat
  db : SimpleDb
  deriving DecidableEq, Repr

/-- Parse synthetic bytes under a fixed context. -/
def parseSimple (ctx : ParseContext) (bytes : SimpleBytes) : Option SimpleDb :=
  if bytes.contextTag = ctx.tag then some bytes.db else none

/-- Total payload-cell count, used by the bounded validation model. -/
def totalCells : List SimpleRow → Nat
  | [] => 0
  | row :: rest => row.cells.length + totalCells rest

/-- Format/resource limits for the simple validator. -/
structure SimpleLimits where
  maxRows : Nat
  maxCells : Nat
  deriving DecidableEq, Repr

/-- The bounded part of simple validation. -/
def WithinSimpleLimits (limits : SimpleLimits) (db : SimpleDb) : Prop :=
  db.rows.length ≤ limits.maxRows ∧ totalCells db.rows ≤ limits.maxCells

/-- Integrity witness produced by successful simple validation. -/
structure SimpleIntegrityWitness (db : SimpleDb) : Prop where
  schemaPresent : db.schema.isEmpty = false

inductive SimpleUnsupported where
  | wrongContext
  deriving DecidableEq, Repr

inductive SimpleCorruption where
  | emptySchema
  deriving DecidableEq, Repr

inductive SimpleLimit where
  | tooManyRows
  | tooManyCells
  deriving DecidableEq, Repr

/-- Validation result with unsupported, corruption and limit failures separated. -/
abbrev SimpleValidation := ExecOutcome SimpleDb SimpleUnsupported SimpleCorruption SimpleLimit

/-- Validate synthetic bytes under a context and resource limits. -/
def validateSimple (ctx : ParseContext) (limits : SimpleLimits) (bytes : SimpleBytes) :
    SimpleValidation :=
  if bytes.contextTag = ctx.tag then
    if bytes.db.rows.length ≤ limits.maxRows then
      if totalCells bytes.db.rows ≤ limits.maxCells then
        if bytes.db.schema.isEmpty = false then .ok bytes.db else .invalid .emptySchema
      else .limit .tooManyCells
    else .limit .tooManyRows
  else .refused .wrongContext

/-- Renumber physical rowids while preserving all payload cells. -/
def renumberRowsFrom : Nat → List SimpleRow → List SimpleRow
  | _, [] => []
  | next, row :: rest => { row with rowid := next } :: renumberRowsFrom (next + 1) rest

/-- Pure canonicalization/rebuild on the simple DB. It resets unstable metadata
and canonicalizes implicit physical rowids. -/
def canonicalizeSimpleDb (db : SimpleDb) : SimpleDb :=
  { schema := db.schema
    rows := renumberRowsFrom 1 db.rows
    metadata := { schemaCookie := 0, rowidPolicy := db.metadata.rowidPolicy } }

/-- Rebuild synthetic bytes under the same fixed output context. -/
def rebuildSimple (ctx : ParseContext) (bytes : SimpleBytes) : Option SimpleBytes :=
  (parseSimple ctx bytes).map fun db => { contextTag := ctx.tag, db := canonicalizeSimpleDb db }

/-- Observe a row according to the rowid policy. -/
def SimpleRow.observe (policy : RowidPolicy) (row : SimpleRow) : Option Nat × List Nat :=
  (match policy with
    | .preserveExplicit => some row.rowid
    | .ignoreImplicit => none,
   row.cells)

/-- Logical observation: schema and row payloads, with rowids handled by policy;
volatile schema cookies are not observed. -/
def SimpleDb.observation (db : SimpleDb) : List SimpleSchema × List (Option Nat × List Nat) :=
  (db.schema, db.rows.map (SimpleRow.observe db.metadata.rowidPolicy))

/-- Same-database relation for the simple model. -/
def SimpleDb.sameDatabase (left right : SimpleDb) : Prop :=
  left.observation = right.observation

/-- A supported query observation: read one payload column from every row. -/
def SimpleDb.selectColumn (column : Nat) (db : SimpleDb) : List (Option Nat) :=
  db.rows.map fun row => row.cells[column]?

/-- The canonicalizer supports databases whose implicit rowids are not part of
the observation contract. -/
def SimpleDb.supportedForCanonicalize (db : SimpleDb) : Prop :=
  db.metadata.rowidPolicy = .ignoreImplicit

end Silmaril.SQLite.Relational.Vacuum
