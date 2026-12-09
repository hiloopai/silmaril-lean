module

import Silmaril.Semantics.SQLite.Relational.Vacuum.Thms

/-! Consumer checks for the executable-independent VACUUM lattice API. -/

namespace Silmaril.SQLite.Relational.Vacuum

private inductive Db where
  | mk (schema data : Nat)
  deriving DecidableEq

private def logical : Contract Db where
  schemaDataEquiv a b := a = b

private theorem logical_refl : logical.Reflexive := by
  intro db
  exact ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩

private def denote : List UInt8 → Option Db
  | [] => none
  | _ :: rest => some (.mk rest.length rest.length)

private def admitted (bytes : List UInt8) : Prop :=
  denote bytes |>.isSome

private theorem admitted_denotes {bytes : List UInt8} (h : admitted bytes) :
    ∃ db, denote bytes = some db := by
  cases bytes with
  | nil => simp [admitted, denote] at h
  | cons _ rest => exact ⟨.mk rest.length rest.length, rfl⟩

example : Sound logical denote (IdentityOn admitted) :=
  identityOn_sound logical_refl admitted (fun {bytes} h => admitted_denotes (bytes := bytes) h)

noncomputable example : CompleteLattice (SoundRel logical denote) := inferInstance

example : ((⊤ : SoundRel logical denote) : Rel (List UInt8)) = TopSound logical denote :=
  SoundRel.top_coe

example : ¬ Deterministic ((Graph (fun _ : Bool => some false)) ⊔
    (Graph (fun _ : Bool => some true))) :=
  Graph.union_not_deterministic

private def oldGate (bytes : List UInt8) : Prop := bytes.length = 1
private def newGate (bytes : List UInt8) : Prop := bytes.length ≤ 2

private theorem gateWiden : Gate.Widens oldGate newGate := by
  intro bytes h
  simp [oldGate] at h
  simp [newGate, h]

example {rel : Rel (List UInt8)} : Gate.restrict oldGate rel ≤ Gate.restrict newGate rel :=
  Gate.widening_inclusion gateWiden

private def observe := denote

private def obsBridge : ObservationBridge logical denote observe Eq where
  decode := id
  denotation := fun {_bytes _obs} h => h
  soundObservation := by
    intro input output h
    subst h
    exact logical_refl input

example : Sound logical denote (ObservationRel observe Eq) :=
  ObservationBridge.observationRel_sound obsBridge

private def ctx : ParseContext := ⟨7⟩
private def limits : SimpleLimits := ⟨4, 8⟩
private def schema : SimpleSchema := ⟨1, 2, false⟩
private def row₁ : SimpleRow := ⟨42, [10, 20]⟩
private def row₂ : SimpleRow := ⟨99, [30, 40]⟩
private def simpleDb : SimpleDb :=
  ⟨[schema], [row₁, row₂], ⟨5, .ignoreImplicit⟩⟩
private def simpleBytes : SimpleBytes := ⟨7, simpleDb⟩

example : validateSimple ctx limits simpleBytes = .ok simpleDb := rfl

example :
    parseSimple ctx simpleBytes = some simpleDb ∧
      SimpleIntegrityWitness simpleDb ∧ WithinSimpleLimits limits simpleDb :=
  Simple.validate_ok_facts rfl

example : (canonicalizeSimpleDb simpleDb).selectColumn 1 = simpleDb.selectColumn 1 :=
  Simple.selectColumn_canonicalize 1 simpleDb

example : simpleDb.sameDatabase (canonicalizeSimpleDb simpleDb) :=
  Simple.sameDatabase_canonicalize_of_supported rfl

example : ∃ output,
    rebuildSimple ctx simpleBytes = some output ∧
      output.db.selectColumn 0 = simpleDb.selectColumn 0 ∧
      simpleDb.sameDatabase output.db := by
  let output : SimpleBytes := { contextTag := 7, db := canonicalizeSimpleDb simpleDb }
  have hparse : parseSimple ctx simpleBytes = some simpleDb := by
    simp [parseSimple, ctx, simpleBytes]
  have hrebuild : rebuildSimple ctx simpleBytes = some output := by
    unfold rebuildSimple
    rw [hparse]
    rfl
  refine ⟨output, hrebuild, ?_, ?_⟩
  · exact Simple.rebuildSimple_query_preserved hparse hrebuild 0
  · exact Simple.rebuildSimple_sameDatabase_of_supported hparse rfl hrebuild

/-! ## Compositional schema-indexed relation example -/

private inductive TableName where
  | account
  | auditLog
  deriving DecidableEq, Repr

private abbrev ExampleRows (_schema : Nat) := List Nat

private def exampleInput : LogicalView TableName Nat ExampleRows where
  catalog
    | .account => some 2
    | .auditLog => some 1
  rows
    | .account, _ => [10, 20]
    | .auditLog, _ => [1, 2, 3]

private def exampleOutput : LogicalView TableName Nat ExampleRows where
  catalog
    | .account => some 2
    | .auditLog => some 1
  rows
    | .account, _ => [10, 20]
    | .auditLog, _ => [7, 8, 9]

private def schemaSame : SchemaRel TableName Nat := fun _ input output => input = output

private def fastEntry : EntryRel TableName Nat ExampleRows :=
  fun _ inputSchema outputSchema inputRows outputRows =>
    inputSchema = outputSchema ∧ inputRows = outputRows

private def broadEntry : EntryRel TableName Nat ExampleRows :=
  fun _ inputSchema outputSchema inputRows outputRows =>
    inputSchema = outputSchema ∧ inputRows.length = outputRows.length

private def mixedEntry : EntryRel TableName Nat ExampleRows :=
  fun name => match name with
    | .account => fastEntry name
    | .auditLog => broadEntry name

private def sideCondition (_input _output : LogicalView TableName Nat ExampleRows) : Prop := True

private theorem exampleDecomposed :
    DecomposedRel schemaSame mixedEntry sideCondition exampleInput exampleOutput := by
  refine ⟨?_, ?_, trivial⟩
  · intro name
    cases name <;> simp [exampleInput, exampleOutput, schemaSame]
  · intro name inputSchema outputSchema hin hout
    cases name <;> simp [exampleInput, exampleOutput, mixedEntry, fastEntry, broadEntry] at hin hout ⊢
    · cases hin; cases hout; simp
    · cases hin; cases hout; simp

/-- Future specialization interface: once the catalog facts are known, a fast
clause for `account` reduces to exact row equality. -/
example :
    fastEntry .account 2 2
      (exampleInput.rows .account 2) (exampleOutput.rows .account 2) := by
  simpa [mixedEntry] using
    DecomposedRel.entry_of exampleDecomposed (name := .account) (inputSchema := 2)
      (outputSchema := 2) rfl rfl

/-- The same mixed family can use a broader clause for a different table. -/
example :
    broadEntry .auditLog 1 1
      (exampleInput.rows .auditLog 1) (exampleOutput.rows .auditLog 1) := by
  simpa [mixedEntry] using
    DecomposedRel.entry_of exampleDecomposed (name := .auditLog) (inputSchema := 1)
      (outputSchema := 1) rfl rfl

private def logicalSame (left right : LogicalView TableName Nat ExampleRows) : Prop :=
  left.catalog = right.catalog ∧
    ∀ name schema, left.catalog name = some schema →
      (left.rows name schema).length = (right.rows name schema).length

private theorem decomposed_to_logicalSame :
    DecomposedRel schemaSame mixedEntry sideCondition ≤ logicalSame := by
  intro input output h
  refine ⟨?_, ?_⟩
  · funext name
    have hc := DecomposedRel.catalog h name
    cases hi : input.catalog name <;> cases ho : output.catalog name <;>
      simp [hi, ho] at hc ⊢
    exact hc
  · intro name schema hin
    rcases DecomposedRel.catalog_some_left h hin with ⟨outputSchema, hout, hschema⟩
    have hentry := DecomposedRel.entry_of h hin hout
    cases name <;> simp [mixedEntry, fastEntry, broadEntry] at hentry
    · exact by cases hschema; exact congrArg List.length hentry.2
    · cases hschema; exact hentry.2

example :
    DecomposedImageRel (B := LogicalView TableName Nat ExampleRows) some
      schemaSame mixedEntry sideCondition ≤ SameDatabase some logicalSame :=
  decomposedImage_le_sameDatabase decomposed_to_logicalSame

#print axioms SoundRel.instCompleteLattice
#print axioms SoundRel.iSup_le_top
#print axioms SoundRel.iInf_empty_coe
#print axioms Graph.deterministic
#print axioms Graph.union_not_deterministic
#print axioms identityOn_sound
#print axioms SemanticExtension.top_inclusion
#print axioms SemanticExtension.exact_on_old_fiber
#print axioms FunctionKernel.le_commonOutput
#print axioms commonOutput_le_sameDatabase
#print axioms ExecOutcome.monadic_success_refines
#print axioms Simple.validate_ok_facts
#print axioms Simple.rebuildSimple_query_preserved
#print axioms Simple.rebuildSimple_sameDatabase_of_supported
#print axioms DecomposedRel.mono
#print axioms DecomposedRel.entry_of
#print axioms decomposedImage_le_sameDatabase
#print axioms decomposedImage_validVacuum

end Silmaril.SQLite.Relational.Vacuum
