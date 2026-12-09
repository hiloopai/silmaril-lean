module

public import Silmaril.Elf.Corpus.SqliteTranslationRecord.Defs
public import Silmaril.Elf.Corpus.SqliteTranslationRecord.WireFixture
public import Silmaril.Formats.Dasl.TranslationRecord.Thms
import Silmaril.Elf.Corpus.SqliteBufferLeaves.Thms
import Silmaril.Elf.TranslationRecord.Thms
import Silmaril.Elf.Staged.Reader.Thms
import Silmaril.Formats.Dasl.TranslationRecord.Tactic

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord

open Silmaril.Formats.Cbor Silmaril.Formats.Dasl Silmaril.Formats.Dasl.TranslationRecord
open Silmaril.Elf.Corpus.SqliteTranslationRecord
open Silmaril.Elf.Corpus.SqliteBufferLeaves
open Silmaril.Elf.TranslationRecord (Invocation code)
open Silmaril.Elf.Staged.Reader (sub_kbytes)
open Silmaril.Elf.Link

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem export_encodes : wireEncode? record = some exportWire := by
  let tree : Shallow Wire.Cid := Shape.record.encode record
  have noLinks : Drisl.links (Wire.toOrdered tree) = [] := rfl
  have valid : ∀ link ∈ Drisl.links (Wire.toOrdered tree), Wire.ValidLink link := by simp [noLinks]
  have bounded : (Wire.canonicalModel tree).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value (Wire.canonicalModel tree)) rfl
  have exactBytes : (Wire.canonicalModel tree).encode.toByteArray = exportWire := rfl
  have parsed := (Wire.canonical_roundtrip tree valid bounded rfl).2
  rw [exactBytes] at parsed
  exact Wire.renderBounded_of_parse parsed

theorem export_decodes : wireDecode? exportWire = some record := wire_roundtrip export_encodes

theorem checked : checkWire checker manifest exportWire = some record := by
  rw [checkWire, export_decodes]
  rfl

theorem threadsafe_codeAt :
    ElfBind.CodeAt Og.file threadsafeDecl.extent.va.toNat (code threadsafeDecl) :=
  DynElf.Rd.run_mono (sub_kbytes Og.bytes.wf_true Og.bytes.toByteArray_eq) _ _ (by decide +kernel)

theorem actual_binding (invoke : Decl → Invocation) (digest : DigestMatches) :
    (machine invoke).Binding record := by
  intro row entry
  simp only [record, List.mem_cons, List.not_mem_nil, or_false] at entry
  rcases entry with rfl | rfl
  · refine ⟨digest, threadsafe_codeAt, ?_⟩
    exact DynElf.Rd.run_mono (sub_kbytes Og.bytes.wf_true Og.bytes.toByteArray_eq) _ _ (by decide +kernel)
  · refine ⟨digest, og_get4.layout.code, ?_⟩
    exact DynElf.Rd.run_mono (sub_kbytes Og.bytes.wf_true Og.bytes.toByteArray_eq) _ _ (by decide +kernel)

theorem covered (invoke : Decl → Invocation) : (machine invoke).Coverage record :=
  fun _ member => member

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem replay (invoke : Decl → Invocation) (digest : DigestMatches) (ready : (machine invoke).MemoryReady) :
    (machine invoke).Valid record := by
  dasl_replay exportWire as record against manifest using Elf.TranslationRecord.sound decoded_by export_decodes
  case model => rfl
  case binding => exact actual_binding invoke digest
  case coverage => exact covered invoke
  case memory => exact ready

end Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord
