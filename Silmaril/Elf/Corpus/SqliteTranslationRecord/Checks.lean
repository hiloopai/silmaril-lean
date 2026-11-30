module

public import Silmaril.Elf.Corpus.SqliteTranslationRecord.Thms
public import Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin.Thms
import Silmaril.Elf.TranslationRecord.Thms
import Silmaril.X86.PureLeaf.Thms
import Silmaril.X86.BufferLeaf.IR.Thms

public section

namespace Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks

open Silmaril.Formats.Dasl Silmaril.Formats.Dasl.TranslationRecord
open Silmaril.Elf.Corpus.SqliteOneByteVarint
open Silmaril.Elf.Corpus.SqliteBufferLeaves
open Silmaril.X86

example : check checker manifest { record with rows := [threadsafeRow] } = false := by decide +kernel
example : check checker manifest { record with rows := [threadsafeRow, getRow, getRow] } = false := by decide +kernel
example : check checker { manifest with required := manifest.required ++ [getDecl] } record = false := by decide +kernel
example : check checker manifest { record with rows := [getRow, threadsafeRow] } = true := by decide +kernel

private def replaceGet (edit : Decl → Decl) : Record :=
  { record with rows := [threadsafeRow, { getRow with decl := edit getDecl }] }

example : check checker manifest (replaceGet fun d => { d with id := threadsafeDecl.id }) = false := by decide +kernel

example : check checker manifest (replaceGet fun d => { d with extent := { d.extent with fileOffset := 0 } }) =
    false := by decide +kernel

example : check checker manifest (replaceGet fun d => { d with targetRef := "be-put4/v1" }) =
    false := by decide +kernel

/-- These are erroneous even if the selected manifest repeats the input's declarations. -/
private def checkBodies (r : Record) : Bool := check checker { manifest with required := r.rows.map Row.decl } r

example : checkBodies (replaceGet fun d => { d with profile := { d.profile with abi := "win64" } }) =
    false := by decide +kernel

example : checkBodies (replaceGet fun d => { d with sourceBytes := [0x8b, 7, 0xf, 0x90, 0xc3] }) =
    false := by decide +kernel

example : checkBodies (replaceGet fun d => { d with targetRef := "unknown" }) = false := by decide +kernel

example :
    check (Elf.TranslationRecord.checker (fun _ => some ⟨.constant 2, []⟩)) manifest record =
      false := by decide +kernel

example :
    check checker manifest { record with rows := [threadsafeRow,
      { getRow with witnessIds := ["producer-says-accepted"], status := .residual ["buffer-proof"] }] } =
      false := by decide +kernel

example :
    Shape.kind.decode? (.string "indirect-call" : Silmaril.Formats.Dasl.Shallow
      Silmaril.Formats.Dasl.Wire.Cid) = none := rfl

/-- The real #5507 wire names another schema. Its proof and artifact scope
are preserved when the translation-record entry point rejects it. -/
theorem varint_schema_boundary :
    CallGraph.wireDecode? DaslJoin.exportWire = some DaslJoin.checkedGraph ∧
      wireDecode? DaslJoin.exportWire = none := by
  refine ⟨DaslJoin.export_decodes, ?_⟩
  exact congrArg (fun parsed => parsed.bind Shape.record.decode?) DaslJoin.export_parses

example : check checker manifest
    { record with provenance := DaslJoin.theoremGraph.provenance } = false := by decide +kernel

example : check checker manifest
    { record with provenance := { provenance with scopeId := "another-scope" } } = false := by decide +kernel

example : check checker manifest
    { record with provenance := { provenance with modelId := "another-model" } } = false := by decide +kernel

-- This pinned -O0 symbol has a frame-using body outside the returning buffer recipes.
example :
    let rejectedProvenance := { provenance with
      artifactSha256 := "0b067388f3f4f5c644dbebd9b832ec18b16fcfa0e857b0b7fa558fb3549bd4f4"
      scopeId := "sqlite-3541-o0-get4/v1" }
    let decl := { getDecl with
      extent := ⟨26, 296, 0x1f8c7, 0x1f8c7, 24⟩
      sourceBytes := O0.get4.code.map (fun b => b.toNat.toUInt8) }
    check checker ⟨rejectedProvenance, [decl]⟩
      ⟨rejectedProvenance, [{ getRow with decl := decl }]⟩ = false := by decide +kernel

/-- Value-level guarantees for the same targets. This interpretation has
no ambient model, ELF or runtime-memory premise. -/
def valueOnly : Semantics checker where
  Model := True
  Bound _ _ := True
  Required := (· ∈ manifest.required)
  Memory _ := True
  Observes decl :=
    match decl.kind with
    | .pure => fun p : PureLeaf.Program =>
      ∀ arg flags, (p.eval arg flags).rax.setWidth 32 = p.result arg
    | .buffer => fun rule : X86.BufferLeaf.Rule =>
      X86.BufferLeaf.IR.Implements (X86.BufferLeaf.IR.recipe rule) rule

theorem values_unconditional : valueOnly.Valid record := by
  refine wire_sound manifest ?_ checked trivial ?_ (fun _ member => member) (fun _ _ => trivial)
  · intro _ d
    rcases d with ⟨id, kind, extent, profile, bytes, targetRef⟩
    cases kind
    · exact fun p _ _ _ _ _ => PureLeaf.Program.eval_result p
    · exact fun rule _ _ _ _ _ => X86.BufferLeaf.IR.recipe_sound rule
  · exact fun _ _ => trivial

#print axioms varint_schema_boundary
#print axioms Silmaril.Formats.Dasl.TranslationRecord.checkWire_iff
#print axioms Silmaril.Formats.Dasl.TranslationRecord.within
#print axioms Silmaril.Formats.Dasl.TranslationRecord.wire_sound
#print axioms Silmaril.Formats.Dasl.TranslationRecord.Relation.union_within
#print axioms Silmaril.Formats.Dasl.TranslationRecord.Relation.compose_within
#print axioms Silmaril.Elf.TranslationRecord.pure_relates
#print axioms Silmaril.Elf.Corpus.SqliteTranslationRecord.export_decodes
#print axioms Silmaril.Elf.Corpus.SqliteTranslationRecord.replay
#print axioms values_unconditional

end Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks
