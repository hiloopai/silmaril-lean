module

public import Silmaril.Formats.Feather.V2.Zstd.Defs
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Zstd

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Zstd

theorem bind_ok {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

theorem ensure_ok {condition : Prop} [Decidable condition] {error : RecordError} {u : Unit} :
    ensure condition error = .ok u ↔ condition := by
  unfold ensure; split <;> simp_all

theorem metadataSize_ok {ipc : Silmaril.Formats.Arrow.Limits} {input : KBytes}
    {offset size : Nat} :
    metadataSize ipc input offset = .ok size ↔
      readEnvelope ipc input offset = .ok (.metadata size) := by
  unfold metadataSize
  split <;> simp_all

theorem readRecord_sound {limits : Zstd.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (read : readRecord limits input schemaSize fields block = .ok rows) :
    Nonempty (RecordWire limits input schemaSize fields block rows) := by
  simp only [readRecord, bind_ok, mapError_ok, ensure_ok, metadataSize_ok, exists_const] at read
  obtain ⟨size, hEnvelope, hMetadataLength, hFit, observed, hBatch, hFields, hRows⟩ := read
  simp only [pure, Except.pure, Except.ok.injEq] at hRows
  exact ⟨⟨size, observed, hEnvelope, hMetadataLength, hFit,
    BodyCompression.readBatch_sound hBatch, hFields, hRows.symm⟩⟩

theorem readRecords_sound {limits : Zstd.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} :
    ∀ {ordinal : Nat} {blocks : List FileBlock} {batches : List (List Row)},
      readRecords limits input schemaSize fields ordinal blocks = .ok batches →
      RecordsWire limits input schemaSize fields blocks batches := by
  intro ordinal blocks
  induction blocks generalizing ordinal with
  | nil =>
    intro batches read
    simp only [readRecords, Except.ok.injEq] at read
    subst read; exact .nil
  | cons block blocks ih =>
    intro batches read
    simp only [readRecords, bind_ok, mapError_ok] at read
    obtain ⟨rows, hRows, rest, hRest, hBatches⟩ := read
    simp only [pure, Except.pure, Except.ok.injEq] at hBatches
    subst hBatches
    exact .cons (readRecord_sound hRows) (ih hRest)

theorem readFile_sound {limits : Zstd.Limits} {input : KBytes} {table : AbstractTable}
    (read : readFile limits input = .ok table) : Rel limits input table := by
  simp only [readFile, bind_ok, mapError_ok] at read
  obtain ⟨index, hIndex, batches, hBatches, hTable⟩ := read
  simp only [pure, Except.pure, Except.ok.injEq] at hTable
  subst hTable
  obtain ⟨hSpan, hFooter, hEnvelope, hEnd, message, hMessage, hHeader, hBodyLength, hEos⟩ :=
    readIndex_exact hIndex
  let schema : SchemaWire limits.observation.ipc input :=
    ⟨index.schemaEnd - 16, index.footer.fields, hEnvelope,
      ⟨message, hMessage, hHeader, hBodyLength⟩⟩
  have fits : BlocksFit index.span.start (16 + schema.size) index.footer.blocks := by
    show BlocksFit index.span.start (16 + (index.schemaEnd - 16)) index.footer.blocks
    rw [← hEnd]; exact index.fits
  exact ⟨⟨index.span, index.footer, schema, hFooter, hSpan, rfl, fits, hEos,
    readRecords_sound hBatches, rfl⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Zstd
