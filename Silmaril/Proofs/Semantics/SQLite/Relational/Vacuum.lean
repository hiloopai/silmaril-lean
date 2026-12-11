module

public import Silmaril.Semantics.SQLite.Relational.Vacuum.Defs

public section

namespace Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum

open Silmaril.SQLite.Relational.Vacuum

universe u v

variable {B : Type u} {Db : Type v}
variable {contract : Contract Db} {denote : B → Option Db}
variable {rel spec left right : Rel B}

namespace Contract

variable {OldDb NewDb : Type*} {embed : OldDb → NewDb}
variable {old : Contract OldDb} {new : Contract NewDb}

 theorem exactOn_weakens (h : old.ExactOn embed new) : old.Weakens embed new :=
  fun {input} {output} hobs => (h input output).mpr hobs

end Contract

namespace SoundRel

noncomputable instance instCompleteLattice : CompleteLattice (SoundRel contract denote) :=
  inferInstance

 theorem top_coe : ((⊤ : SoundRel contract denote) : Rel B) = TopSound contract denote :=
  rfl

 theorem bot_coe : ((⊥ : SoundRel contract denote) : Rel B) = (⊥ : Rel B) :=
  rfl

 theorem iSup_le_top {ι : Sort*} (rels : ι → SoundRel contract denote) :
    ((⨆ i, rels i : SoundRel contract denote) : Rel B) ≤ TopSound contract denote :=
  (⨆ i, rels i : SoundRel contract denote).property

 theorem iInf_le_top {ι : Sort*} (rels : ι → SoundRel contract denote) :
    ((⨅ i, rels i : SoundRel contract denote) : Rel B) ≤ TopSound contract denote :=
  (⨅ i, rels i : SoundRel contract denote).property

 theorem iSup_empty_coe :
    ((⨆ i : Empty, nomatch i : SoundRel contract denote) : Rel B) = (⊥ : Rel B) := by
  ext input output
  simp

 theorem iInf_empty_coe :
    ((⨅ i : Empty, nomatch i : SoundRel contract denote) : Rel B) = TopSound contract denote := by
  ext input output
  simp

 theorem of_le (h : rel ≤ spec) (hs : Sound contract denote spec) :
    Sound contract denote rel :=
  le_trans h hs

end SoundRel

namespace Graph

 theorem deterministic (impl : B → Option B) : Deterministic (Graph impl) :=
  fun {_input _output₁ _output₂} h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)

 theorem le_iff {impl₁ impl₂ : B → Option B} :
    Graph impl₁ ≤ Graph impl₂ ↔ ∀ input output, impl₁ input = some output → impl₂ input = some output :=
  Iff.rfl

 theorem domain_mono {impl₁ impl₂ : B → Option B}
    (h : Graph impl₁ ≤ Graph impl₂) :
    ∀ input, Domain (Graph impl₁) input → Domain (Graph impl₂) input :=
  fun input ⟨output, hout⟩ => ⟨output, h input output hout⟩

 theorem union_not_deterministic :
    ¬ Deterministic ((Graph (fun _ : Bool => some false)) ⊔
      (Graph (fun _ : Bool => some true))) := by
  intro h
  have impossible : false = true :=
    h (input := false) (output₁ := false) (output₂ := true) (Or.inl rfl) (Or.inr rfl)
  cases impossible

end Graph

 theorem deterministic_sup_of_compatible
    (hl : Deterministic left) (hr : Deterministic right)
    (hlr : Compatible left right) (hrl : Compatible right left) :
    Deterministic (left ⊔ right) := by
  intro input output₁ output₂ h₁ h₂
  cases h₁ with
  | inl l₁ =>
      cases h₂ with
      | inl l₂ => exact hl l₁ l₂
      | inr r₂ => exact hlr l₁ r₂
  | inr r₁ =>
      cases h₂ with
      | inl l₂ => exact hrl r₁ l₂
      | inr r₂ => exact hr r₁ r₂

 theorem sound_top {contract : Contract Db} {denote : B → Option Db} :
    Sound contract denote (TopSound contract denote) :=
  le_rfl

 theorem identityOn_sound (hrefl : contract.Reflexive)
    (admitted : B → Prop)
    (hadmit : ∀ ⦃bytes⦄, admitted bytes → ∃ db, denote bytes = some db) :
    Sound contract denote (IdentityOn admitted) := by
  intro input output h
  rcases h with ⟨hin, rfl⟩
  rcases hadmit hin with ⟨db, hdb⟩
  exact ⟨db, db, hdb, hdb, hrefl db⟩

 theorem compacting_mono {compact : Rel B} (h : rel ≤ spec)
    (hc : Compacting compact spec) : Compacting compact rel :=
  le_trans h hc

namespace Gate

 theorem restrict_sound {gate : Gate B}
    (hsound : Sound contract denote rel) : Sound contract denote (Gate.restrict gate rel) :=
  fun input output h => hsound input output h.2

 theorem widening_inclusion {old new : Gate B} (hwiden : Gate.Widens old new) :
    Gate.restrict old rel ≤ Gate.restrict new rel :=
  fun input _output h => ⟨hwiden input h.1, h.2⟩

 theorem relation_inclusion {gate : Gate B} (hrefine : rel ≤ spec) :
    Gate.restrict gate rel ≤ Gate.restrict gate spec :=
  fun input output h => ⟨h.1, hrefine input output h.2⟩

 theorem old_input_iff {old new : Gate B} (hwiden : Gate.Widens old new)
    {input output : B} (hold : old input) :
    Gate.restrict new rel input output ↔ rel input output :=
  ⟨fun h => h.2, fun h => ⟨hwiden input hold, h⟩⟩

end Gate

namespace ObservationBridge

variable {Obs : Type*} {observe : B → Option Obs} {obsRel : Obs → Obs → Prop}

 theorem observationRel_sound
    (bridge : ObservationBridge contract denote observe obsRel) :
    Sound contract denote (ObservationRel observe obsRel) := by
  intro input output h
  rcases h with ⟨inputObs, outputObs, hin, hout, hobs⟩
  exact ⟨bridge.decode inputObs, bridge.decode outputObs,
    bridge.denotation hin, bridge.denotation hout, bridge.soundObservation hobs⟩

 theorem gated_observationRel_sound {gate : Gate B}
    (bridge : ObservationBridge contract denote observe obsRel) :
    Sound contract denote (Gate.restrict gate (ObservationRel observe obsRel)) :=
  Gate.restrict_sound (observationRel_sound bridge)

end ObservationBridge

namespace FunctionKernel

variable {run : B → Option B} {validRebuild : Rel B}

 theorem le_commonOutput (hvalid : Graph run ≤ validRebuild) :
    FunctionKernel run ≤ CommonOutput validRebuild := by
  intro left right h
  rcases h with ⟨output, hleft, hright⟩
  exact ⟨output, hvalid left output hleft, hvalid right output hright⟩

 theorem symmetric : ∀ ⦃left right⦄,
    FunctionKernel run left right → FunctionKernel run right left := by
  intro left right h
  rcases h with ⟨output, hleft, hright⟩
  exact ⟨output, hright, hleft⟩

 theorem transitive : ∀ ⦃a b c⦄,
    FunctionKernel run a b → FunctionKernel run b c → FunctionKernel run a c := by
  intro a b c hab hbc
  rcases hab with ⟨out₁, ha, hb₁⟩
  rcases hbc with ⟨out₂, hb₂, hc⟩
  have hout : out₁ = out₂ := Graph.deterministic run hb₁ hb₂
  exact ⟨out₁, ha, by simpa [← hout] using hc⟩

end FunctionKernel

namespace CommonOutput

variable {validRebuild : Rel B}

 theorem symmetric : ∀ ⦃left right⦄,
    CommonOutput validRebuild left right → CommonOutput validRebuild right left := by
  intro left right h
  rcases h with ⟨output, hleft, hright⟩
  exact ⟨output, hright, hleft⟩

 theorem transitive_of (htrans : CommonOutputTransitive validRebuild) :
    ∀ ⦃a b c⦄,
      CommonOutput validRebuild a b → CommonOutput validRebuild b c →
        CommonOutput validRebuild a c := by
  intro a b c hab hbc
  rcases hab with ⟨out₁, ha, hb₁⟩
  rcases hbc with ⟨out₂, hb₂, hc⟩
  exact htrans ha hb₁ hb₂ hc

end CommonOutput

 theorem commonOutput_le_sameDatabase
    {validRebuild : Rel B} {dbEquiv : Db → Db → Prop}
    (hsound : Sound contract denote validRebuild)
    (accepts_equiv : ∀ ⦃input output⦄, contract.Accepts input output → dbEquiv input output)
    (symm : ∀ ⦃a b⦄, dbEquiv a b → dbEquiv b a)
    (trans : ∀ ⦃a b c⦄, dbEquiv a b → dbEquiv b c → dbEquiv a c) :
    CommonOutput validRebuild ≤ SameDatabase denote dbEquiv := by
  intro left right h
  rcases h with ⟨output, hleft, hright⟩
  rcases hsound left output hleft with ⟨leftDb, outputDb₁, hleftDb, hout₁, hobs₁⟩
  rcases hsound right output hright with ⟨rightDb, outputDb₂, hrightDb, hout₂, hobs₂⟩
  have sameOut : outputDb₁ = outputDb₂ := Option.some.inj (hout₁.symm.trans hout₂)
  subst sameOut
  exact ⟨leftDb, rightDb, hleftDb, hrightDb,
    trans (accepts_equiv hobs₁) (symm (accepts_equiv hobs₂))⟩

 theorem functionKernel_le_sameDatabase
    {run : B → Option B} {validRebuild : Rel B} {dbEquiv : Db → Db → Prop}
    (hvalid : Graph run ≤ validRebuild)
    (hsound : Sound contract denote validRebuild)
    (accepts_equiv : ∀ ⦃input output⦄, contract.Accepts input output → dbEquiv input output)
    (symm : ∀ ⦃a b⦄, dbEquiv a b → dbEquiv b a)
    (trans : ∀ ⦃a b c⦄, dbEquiv a b → dbEquiv b c → dbEquiv a c) :
    FunctionKernel run ≤ SameDatabase denote dbEquiv :=
  le_trans (FunctionKernel.le_commonOutput hvalid)
    (commonOutput_le_sameDatabase hsound accepts_equiv symm trans)

 theorem sameDatabase_le_commonOutput_of_complete
    {validRebuild : Rel B} {dbEquiv : Db → Db → Prop}
    (complete : CompleteForSameDatabase validRebuild denote dbEquiv) :
    SameDatabase denote dbEquiv ≤ CommonOutput validRebuild :=
  complete

namespace CatalogCompatible

variable {Name : Type u} {Schema : Type v} {schemaRel : SchemaRel Name Schema}
variable {input output : Name → Option Schema} {name : Name} {inputSchema : Schema}

 theorem some_left (h : CatalogCompatible schemaRel input output)
    (hin : input name = some inputSchema) :
    ∃ outputSchema, output name = some outputSchema ∧
      schemaRel name inputSchema outputSchema := by
  have hn := h name
  cases hout : output name with
  | none => rw [hin, hout] at hn; cases hn
  | some outputSchema =>
      rw [hin, hout] at hn
      exact ⟨outputSchema, rfl, hn⟩

 theorem some_right (h : CatalogCompatible schemaRel input output)
    {outputSchema : Schema} (hout : output name = some outputSchema) :
    ∃ inputSchema, input name = some inputSchema ∧
      schemaRel name inputSchema outputSchema := by
  have hn := h name
  cases hin : input name with
  | none => rw [hin, hout] at hn; cases hn
  | some inputSchema =>
      rw [hin, hout] at hn
      exact ⟨inputSchema, rfl, hn⟩

end CatalogCompatible

namespace DecomposedRel

variable {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
variable {schemaRel schemaRel' : SchemaRel Name Schema}
variable {entryRel entryRel' : EntryRel Name Schema Rows}
variable {global global' : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
variable {input output : LogicalView Name Schema Rows}

 theorem iff_parts :
    DecomposedRel schemaRel entryRel global input output ↔
      CatalogCompatible schemaRel input.catalog output.catalog ∧
        EntryRelationsHold entryRel input output ∧ global input output :=
  Iff.rfl

 theorem catalog (h : DecomposedRel schemaRel entryRel global input output) :
    CatalogCompatible schemaRel input.catalog output.catalog := h.1

 theorem entries (h : DecomposedRel schemaRel entryRel global input output) :
    EntryRelationsHold entryRel input output := h.2.1

 theorem side (h : DecomposedRel schemaRel entryRel global input output) :
    global input output := h.2.2

 theorem entry_of (h : DecomposedRel schemaRel entryRel global input output)
    {name : Name} {inputSchema outputSchema : Schema}
    (hin : input.catalog name = some inputSchema)
    (hout : output.catalog name = some outputSchema) :
    entryRel name inputSchema outputSchema
      (input.rows name inputSchema) (output.rows name outputSchema) :=
  entries h name inputSchema outputSchema hin hout

 theorem catalog_some_left (h : DecomposedRel schemaRel entryRel global input output)
    {name : Name} {inputSchema : Schema} (hin : input.catalog name = some inputSchema) :
    ∃ outputSchema, output.catalog name = some outputSchema ∧
      schemaRel name inputSchema outputSchema :=
  CatalogCompatible.some_left (catalog h) hin

 theorem mono (hschema : SchemaRel.Le schemaRel schemaRel')
    (hentry : EntryRel.Le entryRel entryRel')
    (hglobal : ∀ ⦃input output⦄, global input output → global' input output) :
    DecomposedRel schemaRel entryRel global ≤ DecomposedRel schemaRel' entryRel' global' := by
  intro input output h
  refine ⟨?_, ?_, hglobal h.2.2⟩
  · intro name
    have hn := h.1 name
    cases hin : input.catalog name <;> cases hout : output.catalog name <;>
      simp [hin, hout] at hn ⊢
    exact hschema name _ _ hn
  · intro name inputSchema outputSchema hin hout
    exact hentry name inputSchema outputSchema _ _ (h.2.1 name inputSchema outputSchema hin hout)

 theorem restrictInput_mono {profile : TableProfile Name Schema Rows}
    {rel rel' : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (hrel : rel ≤ rel') : RestrictInputProfile profile rel ≤ RestrictInputProfile profile rel' :=
  fun input output h => ⟨h.1, hrel input output h.2⟩

 theorem restrictBoth_mono {inputProfile outputProfile : TableProfile Name Schema Rows}
    {rel rel' : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (hrel : rel ≤ rel') :
    RestrictBothProfiles inputProfile outputProfile rel ≤
      RestrictBothProfiles inputProfile outputProfile rel' :=
  fun input output h => ⟨h.1, h.2.1, hrel input output h.2.2⟩

end DecomposedRel

 theorem decomposedImage_le_sameDatabase
    {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    {denoteView : B → Option (LogicalView Name Schema Rows)}
    {schemaRel : SchemaRel Name Schema} {entryRel : EntryRel Name Schema Rows}
    {global : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    {dbEquiv : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (hdb : DecomposedRel schemaRel entryRel global ≤ dbEquiv) :
    DecomposedImageRel denoteView schemaRel entryRel global ≤ SameDatabase denoteView dbEquiv := by
  intro input output h
  rcases h with ⟨inputDb, outputDb, hin, hout, hrel⟩
  exact ⟨inputDb, outputDb, hin, hout, hdb inputDb outputDb hrel⟩

 theorem decomposedImage_validVacuum
    {Name : Type u} {Schema : Type v} {Rows : Schema → Type*}
    {denoteView : B → Option (LogicalView Name Schema Rows)}
    {contract : Contract (LogicalView Name Schema Rows)}
    {schemaRel : SchemaRel Name Schema} {entryRel : EntryRel Name Schema Rows}
    {global : LogicalView Name Schema Rows → LogicalView Name Schema Rows → Prop}
    (haccept : DecomposedRel schemaRel entryRel global ≤ contract.Accepts) :
    ValidVacuum contract denoteView (DecomposedImageRel denoteView schemaRel entryRel global) := by
  intro input output h
  rcases h with ⟨inputDb, outputDb, hin, hout, hrel⟩
  exact ⟨inputDb, outputDb, hin, hout, haccept inputDb outputDb hrel⟩

namespace ExecOutcomeProofs

variable {Refusal Invalid Limit : Type*} {exec : B → ExecOutcome B Refusal Invalid Limit}

 theorem success_deterministic : Deterministic (ExecOutcome.SuccessRel exec) := by
  intro input output₁ output₂ h₁ h₂
  exact ExecOutcome.ok.inj (h₁.symm.trans h₂)

 theorem success_not_refused {input output : B} {reason : Refusal}
    (hs : ExecOutcome.SuccessRel exec input output) : exec input ≠ .refused reason := by
  intro h
  change exec input = .ok output at hs
  rw [h] at hs
  cases hs

 theorem monadic_success_eq {B Refusal Invalid Limit : Type} {m : Type → Type} [Monad m]
    {runM : B → m (ExecOutcome B Refusal Invalid Limit)}
    {eval : {α : Type} → m α → α} {exec : B → ExecOutcome B Refusal Invalid Limit}
    (realization : ExecOutcome.MonadicRealization m runM eval exec) :
    ExecOutcome.SuccessRel (B := B) (fun input => eval (runM input)) =
      ExecOutcome.SuccessRel exec := by
  funext input output
  simp [ExecOutcome.SuccessRel, realization.realizes input]

 theorem monadic_success_refines {B Refusal Invalid Limit : Type} {m : Type → Type} [Monad m]
    {runM : B → m (ExecOutcome B Refusal Invalid Limit)}
    {eval : {α : Type} → m α → α} {exec : B → ExecOutcome B Refusal Invalid Limit}
    {spec : Rel B} (realization : ExecOutcome.MonadicRealization m runM eval exec)
    (hrefine : ExecOutcome.SuccessRel exec ≤ spec) :
    ExecOutcome.SuccessRel (B := B) (fun input => eval (runM input)) ≤ spec := by
  intro input output h
  change eval (runM input) = .ok output at h
  rw [realization.realizes input] at h
  exact hrefine input output h

end ExecOutcomeProofs

namespace Simple

 theorem parseSimple_of_validate_ok {ctx : ParseContext} {limits : SimpleLimits}
    {bytes : SimpleBytes} {db : SimpleDb}
    (h : validateSimple ctx limits bytes = .ok db) :
    parseSimple ctx bytes = some db := by
  unfold validateSimple at h
  split at h
  · rename_i hctx
    split at h
    · split at h
      · split at h
        · cases h
          simp [parseSimple, hctx]
        · cases h
      · cases h
    · cases h
  · cases h

 theorem validate_ok_limits {ctx : ParseContext} {limits : SimpleLimits}
    {bytes : SimpleBytes} {db : SimpleDb}
    (h : validateSimple ctx limits bytes = .ok db) : WithinSimpleLimits limits db := by
  unfold validateSimple at h
  split at h
  · split at h
    · rename_i hrows
      split at h
      · rename_i hcells
        split at h
        · cases h
          exact ⟨hrows, hcells⟩
        · cases h
      · cases h
    · cases h
  · cases h

 theorem validate_ok_integrity {ctx : ParseContext} {limits : SimpleLimits}
    {bytes : SimpleBytes} {db : SimpleDb}
    (h : validateSimple ctx limits bytes = .ok db) : SimpleIntegrityWitness db := by
  unfold validateSimple at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i hschema
          cases h
          exact ⟨hschema⟩
        · cases h
      · cases h
    · cases h
  · cases h

 theorem validate_ok_facts {ctx : ParseContext} {limits : SimpleLimits}
    {bytes : SimpleBytes} {db : SimpleDb}
    (h : validateSimple ctx limits bytes = .ok db) :
    parseSimple ctx bytes = some db ∧ SimpleIntegrityWitness db ∧ WithinSimpleLimits limits db :=
  ⟨parseSimple_of_validate_ok h, validate_ok_integrity h, validate_ok_limits h⟩

 theorem selectColumn_renumberRowsFrom (column next : Nat) (rows : List SimpleRow) :
    (renumberRowsFrom next rows).map (fun row => row.cells[column]?) =
      rows.map (fun row => row.cells[column]?) := by
  induction rows generalizing next with
  | nil => rfl
  | cons row rest ih => simp [renumberRowsFrom, ih]

 theorem selectColumn_canonicalize (column : Nat) (db : SimpleDb) :
    (canonicalizeSimpleDb db).selectColumn column = db.selectColumn column := by
  simp [SimpleDb.selectColumn, canonicalizeSimpleDb, selectColumn_renumberRowsFrom]

 theorem observe_ignore_renumberRowsFrom (next : Nat) (rows : List SimpleRow) :
    (renumberRowsFrom next rows).map (SimpleRow.observe .ignoreImplicit) =
      rows.map (SimpleRow.observe .ignoreImplicit) := by
  induction rows generalizing next with
  | nil => rfl
  | cons row rest ih => simp [renumberRowsFrom, SimpleRow.observe, ih]

 theorem observation_canonicalize_of_ignore {db : SimpleDb}
    (h : db.supportedForCanonicalize) :
    (canonicalizeSimpleDb db).observation = db.observation := by
  cases db with
  | mk schema rows metadata =>
      cases metadata with
      | mk schemaCookie policy =>
          simp [SimpleDb.supportedForCanonicalize] at h
          subst h
          simp [SimpleDb.observation, canonicalizeSimpleDb, observe_ignore_renumberRowsFrom]

 theorem sameDatabase_canonicalize_of_supported {db : SimpleDb}
    (h : db.supportedForCanonicalize) :
    db.sameDatabase (canonicalizeSimpleDb db) := by
  exact (observation_canonicalize_of_ignore h).symm

 theorem rebuildSimple_query_preserved {ctx : ParseContext} {input output : SimpleBytes}
    {db : SimpleDb} (hparse : parseSimple ctx input = some db)
    (hrebuild : rebuildSimple ctx input = some output) (column : Nat) :
    output.db.selectColumn column = db.selectColumn column := by
  unfold rebuildSimple at hrebuild
  rw [hparse] at hrebuild
  cases hrebuild
  exact selectColumn_canonicalize column db

 theorem rebuildSimple_sameDatabase_of_supported {ctx : ParseContext} {input output : SimpleBytes}
    {db : SimpleDb} (hparse : parseSimple ctx input = some db)
    (hsupported : db.supportedForCanonicalize)
    (hrebuild : rebuildSimple ctx input = some output) :
    db.sameDatabase output.db := by
  unfold rebuildSimple at hrebuild
  rw [hparse] at hrebuild
  cases hrebuild
  exact sameDatabase_canonicalize_of_supported hsupported

end Simple

namespace SemanticExtension

variable {OldDb NewDb : Type*} {embed : OldDb → NewDb}
variable {oldContract : Contract OldDb} {newContract : Contract NewDb}
variable {oldDenote : B → Option OldDb} {newDenote : B → Option NewDb}

 theorem top_inclusion
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote) :
    TopSound oldContract oldDenote ≤ TopSound newContract newDenote := by
  intro input output h
  rcases h with ⟨inputDb, outputDb, hin, hout, hobs⟩
  exact ⟨embed inputDb, embed outputDb, ext.denotation hin, ext.denotation hout, ext.contract hobs⟩

 theorem sound_lift
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote)
    {rel : Rel B} (sound : Sound oldContract oldDenote rel) :
    Sound newContract newDenote rel :=
  le_trans sound (top_inclusion ext)

 def soundRel_lift
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote)
    (rel : SoundRel oldContract oldDenote) : SoundRel newContract newDenote :=
  ⟨rel.1, sound_lift ext rel.2⟩

 theorem implementation_inclusion_preserved
    (ext : SemanticExtension (B := B) embed oldContract newContract oldDenote newDenote)
    {impl spec : Rel B} (hrefine : Refines impl spec) (hspec : Sound oldContract oldDenote spec) :
    Sound newContract newDenote impl :=
  sound_lift ext (SoundRel.of_le hrefine hspec)

 theorem exact_on_old_fiber
    (hexact : oldContract.ExactOn embed newContract)
    {input output : B}
    (hin : OldFiber (B := B) embed oldDenote newDenote input)
    (hout : OldFiber (B := B) embed oldDenote newDenote output) :
    TopSound newContract newDenote input output ↔ TopSound oldContract oldDenote input output := by
  constructor
  · intro h
    rcases hin with ⟨oldInput, holdInput, hnewInput⟩
    rcases hout with ⟨oldOutput, holdOutput, hnewOutput⟩
    rcases h with ⟨newInput, newOutput, hni, hno, hobs⟩
    have eqInput : newInput = embed oldInput := Option.some.inj (hni.symm.trans hnewInput)
    have eqOutput : newOutput = embed oldOutput := Option.some.inj (hno.symm.trans hnewOutput)
    rw [eqInput, eqOutput] at hobs
    exact ⟨oldInput, oldOutput, holdInput, holdOutput, (hexact oldInput oldOutput).mp hobs⟩
  · intro h
    rcases h with ⟨oldInput, oldOutput, holdInput, holdOutput, hobs⟩
    rcases hin with ⟨fiberInput, hfiberInput, hnewInput⟩
    rcases hout with ⟨fiberOutput, hfiberOutput, hnewOutput⟩
    have eqInput : oldInput = fiberInput := Option.some.inj (holdInput.symm.trans hfiberInput)
    have eqOutput : oldOutput = fiberOutput := Option.some.inj (holdOutput.symm.trans hfiberOutput)
    rw [eqInput, eqOutput] at hobs
    exact ⟨embed fiberInput, embed fiberOutput, hnewInput, hnewOutput,
      (hexact fiberInput fiberOutput).mpr hobs⟩

end SemanticExtension

end Silmaril.Proofs.Semantics.SQLite.Relational.Vacuum
