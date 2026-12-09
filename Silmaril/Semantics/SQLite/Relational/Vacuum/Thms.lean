module

public import Silmaril.Semantics.SQLite.Relational.Vacuum.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum

@[expose] public section

namespace Silmaril.SQLite.Relational.Vacuum

universe u v

variable {B : Type u} {Db : Type v}
variable {contract : Contract Db} {denote : B → Option Db}
variable {rel spec left right : Rel B}

namespace Contract

variable {OldDb NewDb : Type*} {embed : OldDb → NewDb}
variable {old : Contract OldDb} {new : Contract NewDb}

/-- Exact old-fiber agreement implies one-way preservation. -/
theorem exactOn_weakens (h : old.ExactOn embed new) : old.Weakens embed new :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Contract.exactOn_weakens h

end Contract

namespace SoundRel

/-- Sound VACUUM relations form a complete lattice under inclusion. -/
noncomputable instance instCompleteLattice : CompleteLattice (SoundRel contract denote) :=
  inferInstance

/-- The lattice top is the sound image relation, not the universal byte relation. -/
theorem top_coe : ((⊤ : SoundRel contract denote) : Rel B) = TopSound contract denote :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.SoundRel.top_coe

/-- The empty join is the empty relation. -/
theorem bot_coe : ((⊥ : SoundRel contract denote) : Rel B) = (⊥ : Rel B) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.SoundRel.bot_coe

/-- Arbitrary joins remain included in the sound top relation. -/
theorem iSup_le_top {ι : Sort*} (rels : ι → SoundRel contract denote) :
    ((⨆ i, rels i : SoundRel contract denote) : Rel B) ≤ TopSound contract denote :=
  (⨆ i, rels i : SoundRel contract denote).property

/-- Arbitrary meets remain included in the sound top relation. -/
theorem iInf_le_top {ι : Sort*} (rels : ι → SoundRel contract denote) :
    ((⨅ i, rels i : SoundRel contract denote) : Rel B) ≤ TopSound contract denote :=
  (⨅ i, rels i : SoundRel contract denote).property

/-- Supremum of an empty family is bottom. -/
theorem iSup_empty_coe :
    ((⨆ i : Empty, nomatch i : SoundRel contract denote) : Rel B) = (⊥ : Rel B) := by
  ext input output
  simp

/-- Infimum of an empty family is the sound top relation. -/
theorem iInf_empty_coe :
    ((⨅ i : Empty, nomatch i : SoundRel contract denote) : Rel B) = TopSound contract denote := by
  ext input output
  simp

/-- A subrelation of a sound relation is sound. -/
theorem of_le (h : rel ≤ spec) (hs : Sound contract denote spec) :
    Sound contract denote rel :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.SoundRel.of_le h hs

end SoundRel

namespace Graph

/-- Partial function graphs are deterministic implementations. -/
theorem deterministic (impl : B → Option B) : Deterministic (Graph impl) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Graph.deterministic impl

/-- Graph inclusion is pointwise agreement of the larger implementation on the
smaller implementation's defined inputs. -/
theorem le_iff {impl₁ impl₂ : B → Option B} :
    Graph impl₁ ≤ Graph impl₂ ↔ ∀ input output, impl₁ input = some output → impl₂ input = some output :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Graph.le_iff

/-- Graph inclusion widens (or preserves) the defined domain. -/
theorem domain_mono {impl₁ impl₂ : B → Option B}
    (h : Graph impl₁ ≤ Graph impl₂) :
    ∀ input, Domain (Graph impl₁) input → Domain (Graph impl₂) input :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Graph.domain_mono h

/-- Deterministic functions are not closed under arbitrary unions. -/
theorem union_not_deterministic :
    ¬ Deterministic ((Graph (fun _ : Bool => some false)) ⊔
      (Graph (fun _ : Bool => some true))) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Graph.union_not_deterministic

end Graph

/-- Compatible deterministic branches have a deterministic union. -/
theorem deterministic_sup_of_compatible
    (hl : Deterministic left) (hr : Deterministic right)
    (hlr : Compatible left right) (hrl : Compatible right left) :
    Deterministic (left ⊔ right) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.deterministic_sup_of_compatible hl hr hlr hrl

/-- `TopSound` is sound by construction. -/
theorem sound_top {contract : Contract Db} {denote : B → Option Db} :
    Sound contract denote (TopSound contract denote) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.sound_top

/-- Identity is sound on any admitted byte domain when the fixed observation
contract is reflexive on decoded databases.  This is logical identity only;
space compaction is a separate predicate. -/
theorem identityOn_sound (hrefl : contract.Reflexive)
    (admitted : B → Prop)
    (hadmit : ∀ ⦃bytes⦄, admitted bytes → ∃ db, denote bytes = some db) :
    Sound contract denote (IdentityOn admitted) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.identityOn_sound hrefl admitted hadmit

/-- Compaction obligations are downward closed under implementation refinement. -/
theorem compacting_mono {compact : Rel B} (h : rel ≤ spec)
    (hc : Compacting compact spec) : Compacting compact rel :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.compacting_mono h hc

namespace Gate

/-- Gating a sound relation to fewer inputs preserves soundness. -/
theorem restrict_sound {gate : Gate B}
    (hsound : Sound contract denote rel) : Sound contract denote (restrict gate rel) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Gate.restrict_sound hsound

/-- Widening a support gate admits at least the old gated relation.  This is
about admission only, not semantic-domain extension or implementation choice. -/
theorem widening_inclusion {old new : Gate B} (hwiden : Widens old new) :
    restrict old rel ≤ restrict new rel :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Gate.widening_inclusion hwiden

/-- Implementation inclusion/refinement inside one fiber is a separate axis
from gate widening. -/
theorem relation_inclusion {gate : Gate B} (hrefine : rel ≤ spec) :
    restrict gate rel ≤ restrict gate spec :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Gate.relation_inclusion hrefine

/-- On an input admitted by the old gate, widening the gate leaves the fixed
relation's output choices unchanged. -/
theorem old_input_iff {old new : Gate B} (hwiden : Widens old new)
    {input output : B} (hold : old input) :
    restrict new rel input output ↔ rel input output :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Gate.old_input_iff hwiden hold

end Gate

namespace ObservationBridge

variable {Obs : Type*} {observe : B → Option Obs} {obsRel : Obs → Obs → Prop}

/-- Conditional bridge from a byte observation relation to the sound VACUUM
relation lattice.  A concrete `observe`/`verifyRebuild` API can instantiate this
without coupling this module to its support-profile lattice. -/
theorem observationRel_sound
    (bridge : ObservationBridge contract denote observe obsRel) :
    Sound contract denote (ObservationRel observe obsRel) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.ObservationBridge.observationRel_sound bridge

/-- The observation bridge remains sound when guarded by an independent support gate. -/
theorem gated_observationRel_sound {gate : Gate B}
    (bridge : ObservationBridge contract denote observe obsRel) :
    Sound contract denote (Gate.restrict gate (ObservationRel observe obsRel)) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.ObservationBridge.gated_observationRel_sound bridge

end ObservationBridge

namespace FunctionKernel

variable {run : B → Option B} {validRebuild : Rel B}

/-- The deterministic successful kernel is included in any valid-rebuild
common-output relation that contains the implementation graph. -/
theorem le_commonOutput (hvalid : Graph run ≤ validRebuild) :
    FunctionKernel run ≤ CommonOutput validRebuild :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.FunctionKernel.le_commonOutput hvalid

/-- Function kernels are symmetric. -/
theorem symmetric : ∀ ⦃left right⦄,
    FunctionKernel run left right → FunctionKernel run right left :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.FunctionKernel.symmetric

/-- Function kernels are transitive; arbitrary common-output relations are not
claimed transitive without an explicit joinability hypothesis. -/
theorem transitive : ∀ ⦃a b c⦄,
    FunctionKernel run a b → FunctionKernel run b c → FunctionKernel run a c :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.FunctionKernel.transitive

end FunctionKernel

namespace CommonOutput

variable {validRebuild : Rel B}

/-- Common-output relations are symmetric. -/
theorem symmetric : ∀ ⦃left right⦄,
    CommonOutput validRebuild left right → CommonOutput validRebuild right left :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.CommonOutput.symmetric

/-- A common-output relation is transitive only under an explicit common-output
joinability condition. -/
theorem transitive_of (htrans : CommonOutputTransitive validRebuild) :
    ∀ ⦃a b c⦄,
      CommonOutput validRebuild a b → CommonOutput validRebuild b c →
        CommonOutput validRebuild a c :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.CommonOutput.transitive_of htrans

end CommonOutput

/-- Any sound valid-rebuild relation whose contract observations imply a
symmetric/transitive database equivalence maps common-output related inputs into
the broad same-database relation. -/
theorem commonOutput_le_sameDatabase
    {validRebuild : Rel B} {dbEquiv : Db → Db → Prop}
    (hsound : Sound contract denote validRebuild)
    (accepts_equiv : ∀ ⦃input output⦄, contract.Accepts input output → dbEquiv input output)
    (symm : ∀ ⦃a b⦄, dbEquiv a b → dbEquiv b a)
    (trans : ∀ ⦃a b c⦄, dbEquiv a b → dbEquiv b c → dbEquiv a c) :
    CommonOutput validRebuild ≤ SameDatabase denote dbEquiv :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.commonOutput_le_sameDatabase
    hsound accepts_equiv symm trans

/-- Deterministic successful kernels inherit the same-database inclusion through
any sound valid-rebuild relation that contains their graph. -/
theorem functionKernel_le_sameDatabase
    {run : B → Option B} {validRebuild : Rel B} {dbEquiv : Db → Db → Prop}
    (hvalid : Graph run ≤ validRebuild)
    (hsound : Sound contract denote validRebuild)
    (accepts_equiv : ∀ ⦃input output⦄, contract.Accepts input output → dbEquiv input output)
    (symm : ∀ ⦃a b⦄, dbEquiv a b → dbEquiv b a)
    (trans : ∀ ⦃a b c⦄, dbEquiv a b → dbEquiv b c → dbEquiv a c) :
    FunctionKernel run ≤ SameDatabase denote dbEquiv :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.functionKernel_le_sameDatabase
    hvalid hsound accepts_equiv symm trans

/-- The converse from same-database to common-output requires an explicit
completeness hypothesis. -/
theorem sameDatabase_le_commonOutput_of_complete
    {validRebuild : Rel B} {dbEquiv : Db → Db → Prop}
    (complete : CompleteForSameDatabase validRebuild denote dbEquiv) :
    SameDatabase denote dbEquiv ≤ CommonOutput validRebuild :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.sameDatabase_le_commonOutput_of_complete
    complete

namespace CatalogCompatible

variable {Name : Type u} {Schema : Type v} {schemaRel : SchemaRel Name Schema}
variable {input output : Name → Option Schema} {name : Name} {inputSchema : Schema}

/-- Case rule: an input catalog entry has a corresponding output entry with
compatible typed schema metadata. -/
theorem some_left (h : CatalogCompatible schemaRel input output)
    (hin : input name = some inputSchema) :
    ∃ outputSchema, output name = some outputSchema ∧
      schemaRel name inputSchema outputSchema :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.CatalogCompatible.some_left h hin

/-- Case rule: an output catalog entry came from a corresponding input entry. -/
theorem some_right (h : CatalogCompatible schemaRel input output)
    {outputSchema : Schema} (hout : output name = some outputSchema) :
    ∃ inputSchema, input name = some inputSchema ∧
      schemaRel name inputSchema outputSchema :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.CatalogCompatible.some_right h hout

end CatalogCompatible

namespace DecomposedRel

variable {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
variable {schemaRel schemaRel' : SchemaRel Name Schema}
variable {entryRel entryRel' : EntryRel Name Schema Rows}
variable {global global' : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
variable {input output : LogicalView Name Schema Rows}

/-- Iff for the relation actually defined by decomposition. -/
theorem iff_parts :
    DecomposedRel schemaRel entryRel global input output ↔
      CatalogCompatible schemaRel input.catalog output.catalog ∧
        EntryRelationsHold entryRel input output ∧ global input output :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.iff_parts

/-- Extract the catalog correspondence part. -/
theorem catalog (h : DecomposedRel schemaRel entryRel global input output) :
    CatalogCompatible schemaRel input.catalog output.catalog :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.catalog h

/-- Extract the per-table entry relation family. -/
theorem entries (h : DecomposedRel schemaRel entryRel global input output) :
    EntryRelationsHold entryRel input output :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.entries h

/-- Extract the global side conditions. -/
theorem side (h : DecomposedRel schemaRel entryRel global input output) :
    global input output :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.side h

/-- Specialization rule for a known named table. -/
theorem entry_of (h : DecomposedRel schemaRel entryRel global input output)
    {name : Name} {inputSchema outputSchema : Schema}
    (hin : input.catalog name = some inputSchema)
    (hout : output.catalog name = some outputSchema) :
    entryRel name inputSchema outputSchema
      (input.rows name inputSchema) (output.rows name outputSchema) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.entry_of h hin hout

/-- Catalog-specialization rule for a known input table. -/
theorem catalog_some_left (h : DecomposedRel schemaRel entryRel global input output)
    {name : Name} {inputSchema : Schema} (hin : input.catalog name = some inputSchema) :
    ∃ outputSchema, output.catalog name = some outputSchema ∧
      schemaRel name inputSchema outputSchema :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.catalog_some_left h hin

/-- Monotonicity under genuine subrelation inclusion of schema relation,
entry-family relation and global side condition. -/
theorem mono (hschema : SchemaRel.Le schemaRel schemaRel')
    (hentry : EntryRel.Le entryRel entryRel')
    (hglobal : ∀ ⦃input output⦄, global input output → global' input output) :
    DecomposedRel schemaRel entryRel global ≤ DecomposedRel schemaRel' entryRel' global' :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.mono
    hschema hentry hglobal

/-- Input-profile restriction is monotone in the underlying relation; output is
not restricted unless separately claimed. -/
theorem restrictInput_mono {profile : TableProfile Name Schema Rows}
    {rel rel' : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (hrel : rel ≤ rel') : RestrictInputProfile profile rel ≤ RestrictInputProfile profile rel' :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.restrictInput_mono hrel

/-- Two-sided profile restriction is also monotone when explicitly used. -/
theorem restrictBoth_mono {inputProfile outputProfile : TableProfile Name Schema Rows}
    {rel rel' : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (hrel : rel ≤ rel') :
    RestrictBothProfiles inputProfile outputProfile rel ≤
      RestrictBothProfiles inputProfile outputProfile rel' :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.DecomposedRel.restrictBoth_mono hrel

end DecomposedRel

/-- Lift a decomposed logical relation into `SameDatabase` under an explicit
observation/equivalence theorem. -/
theorem decomposedImage_le_sameDatabase
    {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    {denoteView : B → Option (LogicalView Name Schema Rows)}
    {schemaRel : SchemaRel Name Schema} {entryRel : EntryRel Name Schema Rows}
    {global : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    {dbEquiv : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (hdb : DecomposedRel schemaRel entryRel global ≤ dbEquiv) :
    DecomposedImageRel denoteView schemaRel entryRel global ≤ SameDatabase denoteView dbEquiv :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.decomposedImage_le_sameDatabase hdb

/-- Lift a decomposed logical relation into `ValidVacuum` under an explicit
observation-contract theorem. -/
theorem decomposedImage_validVacuum
    {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    {denoteView : B → Option (LogicalView Name Schema Rows)}
    {contract : Contract (LogicalView Name Schema Rows)}
    {schemaRel : SchemaRel Name Schema} {entryRel : EntryRel Name Schema Rows}
    {global : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (haccept : DecomposedRel schemaRel entryRel global ≤ contract.Accepts) :
    ValidVacuum contract denoteView (DecomposedImageRel denoteView schemaRel entryRel global) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.decomposedImage_validVacuum haccept

namespace ExecOutcome

variable {Refusal Invalid Limit : Type*} {exec : B → ExecOutcome B Refusal Invalid Limit}

/-- Successful executable fibers are deterministic. Refusal, invalid-input and
limit fibers stay separate in `ExecOutcome`. -/
theorem success_deterministic : Deterministic (SuccessRel exec) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.ExecOutcomeProofs.success_deterministic

/-- A successful output is disjoint from the refusal fiber. -/
theorem success_not_refused {input output : B} {reason : Refusal}
    (hs : SuccessRel exec input output) : exec input ≠ .refused reason :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.ExecOutcomeProofs.success_not_refused hs

/-- Monadic realization theorem: if an existing monad/VFS interpreter evaluates
to a pure executable, success-fiber refinement transfers. -/
theorem monadic_success_refines {B Refusal Invalid Limit : Type} {m : Type → Type} [Monad m]
    {runM : B → m (ExecOutcome B Refusal Invalid Limit)}
    {eval : {α : Type} → m α → α} {exec : B → ExecOutcome B Refusal Invalid Limit}
    {spec : Rel B} (realization : MonadicRealization m runM eval exec)
    (hrefine : SuccessRel exec ≤ spec) :
    SuccessRel (B := B) (fun input => eval (runM input)) ≤ spec :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.ExecOutcomeProofs.monadic_success_refines
    realization hrefine

end ExecOutcome

namespace Simple

/-- Successful validation entails successful parse, an integrity witness and
resource/format limits; unsupported, corruption and limit failures are separate
constructors and therefore cannot produce this theorem's premise. -/
theorem validate_ok_facts {ctx : ParseContext} {limits : SimpleLimits}
    {bytes : SimpleBytes} {db : SimpleDb}
    (h : validateSimple ctx limits bytes = .ok db) :
    parseSimple ctx bytes = some db ∧ SimpleIntegrityWitness db ∧ WithinSimpleLimits limits db :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Simple.validate_ok_facts h

/-- Pure canonicalization preserves supported column observations. -/
theorem selectColumn_canonicalize (column : Nat) (db : SimpleDb) :
    (canonicalizeSimpleDb db).selectColumn column = db.selectColumn column :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Simple.selectColumn_canonicalize column db

/-- Pure canonicalization preserves the simple same-database observation under
the explicit implicit-rowid policy. -/
theorem sameDatabase_canonicalize_of_supported {db : SimpleDb}
    (h : db.supportedForCanonicalize) :
    db.sameDatabase (canonicalizeSimpleDb db) :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Simple.sameDatabase_canonicalize_of_supported h

/-- Rebuilding parsed synthetic bytes preserves nontrivial supported query
observations. -/
theorem rebuildSimple_query_preserved {ctx : ParseContext} {input output : SimpleBytes}
    {db : SimpleDb} (hparse : parseSimple ctx input = some db)
    (hrebuild : rebuildSimple ctx input = some output) (column : Nat) :
    output.db.selectColumn column = db.selectColumn column :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Simple.rebuildSimple_query_preserved
    hparse hrebuild column

/-- Rebuilding parsed synthetic bytes preserves same-database observations when
the explicit rowid policy says implicit rowids are unobserved. -/
theorem rebuildSimple_sameDatabase_of_supported {ctx : ParseContext} {input output : SimpleBytes}
    {db : SimpleDb} (hparse : parseSimple ctx input = some db)
    (hsupported : db.supportedForCanonicalize)
    (hrebuild : rebuildSimple ctx input = some output) :
    db.sameDatabase output.db :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.Simple.rebuildSimple_sameDatabase_of_supported
    hparse hsupported hrebuild

end Simple

namespace SemanticExtension

variable {OldDb NewDb : Type*} {embed : OldDb → NewDb}
variable {oldContract : Contract OldDb} {newContract : Contract NewDb}
variable {oldDenote : B → Option OldDb} {newDenote : B → Option NewDb}

/-- Semantic-domain extension gives only inclusion of old sound byte pairs into
new sound byte pairs.  The new domain may admit old-input/new-output pairs. -/
theorem top_inclusion
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote) :
    TopSound oldContract oldDenote ≤ TopSound newContract newDenote :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.SemanticExtension.top_inclusion ext

/-- A sound implementation relation remains sound after a semantic-domain extension. -/
theorem sound_lift
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote)
    {rel : Rel B} (sound : Sound oldContract oldDenote rel) :
    Sound newContract newDenote rel :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.SemanticExtension.sound_lift ext sound

/-- Lift a sound-relation lattice element across a semantic-domain extension. -/
def soundRel_lift
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote)
    (rel : SoundRel oldContract oldDenote) : SoundRel newContract newDenote :=
  ⟨rel.1, sound_lift ext rel.2⟩

/-- Inclusion/refinement inside one old fiber is preserved by semantic extension. -/
theorem implementation_inclusion_preserved
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote)
    {impl spec : Rel B} (hrefine : Refines impl spec) (hspec : Sound oldContract oldDenote spec) :
    Sound newContract newDenote impl :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.SemanticExtension.implementation_inclusion_preserved
    ext hrefine hspec

/-- Exact restriction needs both old-fiber denotation agreement and exact
contract reflection.  If equivalence or limits change without reflection, only
`top_inclusion` is available. -/
theorem exact_on_old_fiber
    (hexact : oldContract.ExactOn embed newContract)
    {input output : B}
    (hin : OldFiber (B := B) embed oldDenote newDenote input)
    (hout : OldFiber (B := B) embed oldDenote newDenote output) :
    TopSound newContract newDenote input output ↔ TopSound oldContract oldDenote input output :=
  _root_.Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum.SemanticExtension.exact_on_old_fiber hexact hin hout

end SemanticExtension

end Silmaril.SQLite.Relational.Vacuum
