module

public import Silmaril.Formats.Parquet.PageBody.Table.Defs
import Silmaril.Formats.Compression.Lossless.Thms
import Silmaril.Formats.Compression.ContainerSpec.Thms
import Silmaril.Formats.Compression.Gzip.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem gzipZstd_le : gzipZstd.le table := by
  intro id e found
  simp only [Lossless.Table.lookup, gzipZstd] at found
  split at found
  · rename_i two
    subst two
    cases found
    exact ⟨_, rfl, fun _ _ h => h⟩
  · split at found
    · rename_i six
      subst six
      cases found
      exact ⟨_, rfl, fun _ _ h => h⟩
    · cases found

theorem lookup_table {id : Int} {codec : Payload.Codec} (found : Payload.Codec.ofId id = some codec) :
    table.Decodes id = fun stored plain => Expands codec stored plain := by
  funext stored plain
  simp only [Lossless.Table.Decodes, Lossless.Table.lookup, table, binding, found]
  cases codec <;> simp [Expands]

theorem codecSlice_iff {codecId : Int} {compressed uncompressed : Nat} {stored plain : List UInt8} :
    CodecSlice codecId compressed uncompressed stored plain ↔
      stored.length = compressed ∧ plain.length = uncompressed ∧ table.Decodes codecId stored plain := by
  unfold CodecSlice
  cases found : Payload.Codec.ofId codecId with
  | none =>
    have missing : table.lookup codecId = none := by
      simp [Lossless.Table.lookup, table, binding, found]
    simp [Lossless.Table.Decodes, missing]
  | some codec =>
    rw [lookup_table found]
    simp

theorem gzip_encoder_expands (plain : List UInt8) : Expands .gzip (Gzip.encoder plain) plain := by
  have round := Gzip.roundTrip plain []
  rw [List.append_nil, ← Gzip.member_eq_decoder] at round
  obtain ⟨header, member⟩ := ContainerSpec.gzipMember_iff.mp round
  exact .last member

theorem gzip_encodable (n : Nat) : table.EncodableUpTo Payload.Codec.gzip.id n := by
  intro plain _
  refine ⟨Gzip.encoder plain, ?_⟩
  rw [lookup_table (codec := .gzip) rfl]
  exact gzip_encoder_expands plain

theorem gzipZstd_gzip_encodable (n : Nat) : gzipZstd.EncodableUpTo Payload.Codec.gzip.id n :=
  fun plain _ => ⟨Gzip.encoder plain, Expands .gzip, rfl, gzip_encoder_expands plain⟩

theorem uncompressed_encodable (n : Nat) : table.EncodableUpTo Payload.Codec.uncompressed.id n := by
  intro plain _
  refine ⟨plain, ?_⟩
  rw [lookup_table (codec := .uncompressed) rfl]
  rfl

end Silmaril.Proofs.Formats.Parquet.PageBody
