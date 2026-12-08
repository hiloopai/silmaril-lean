module

public import Silmaril.Formats.Parquet.PageBody.Collection.Defs
public import Silmaril.Formats.Parquet.PageBody.Table.Thms
public import Silmaril.Formats.Parquet.PageBody.Thms
public import Silmaril.Formats.Parquet.Payload.Thms
public import Silmaril.Formats.Compression.Lossless.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody.Collection

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem sliceWith_table_iff {codecId : Int} {compressed uncompressed : Nat} {stored expanded : List UInt8} :
    SliceWith table codecId compressed uncompressed stored expanded ↔
      CodecSlice codecId compressed uncompressed stored expanded :=
  codecSlice_iff.symm

theorem holdsWith_table_iff (codecId : Int) (sizes : ScalarPage.Sizes) (version : ScalarPage.Version)
    (stored : List UInt8) (e : Expanded) :
    HoldsWith table codecId sizes version stored e ↔ Holds codecId sizes version stored e := by
  cases e <;> simp only [HoldsWith, Holds, sliceWith_table_iff]

theorem sliceWith_mono {t u : Lossless.Table Lossless.Bytes Int} (le : t.le u) {codecId : Int}
    {compressed uncompressed : Nat} {stored expanded : List UInt8}
    (h : SliceWith t codecId compressed uncompressed stored expanded) :
    SliceWith u codecId compressed uncompressed stored expanded :=
  ⟨h.1, h.2.1, Lossless.decodes_mono le h.2.2⟩

theorem holdsWith_mono {t u : Lossless.Table Lossless.Bytes Int} (le : t.le u) {codecId : Int}
    {sizes : ScalarPage.Sizes} {version : ScalarPage.Version} {stored : List UInt8} :
    ∀ {e : Expanded}, HoldsWith t codecId sizes version stored e → HoldsWith u codecId sizes version stored e
  | .v1 _, ⟨hv, hs⟩ => ⟨hv, sliceWith_mono le hs⟩
  | .v2 _ _, ⟨n, r, rb, db, ic, hv, h1, h2, h3, enc, he, hs⟩ =>
    ⟨n, r, rb, db, ic, hv, h1, h2, h3, enc, he, sliceWith_mono le hs⟩

theorem sliceWith_missing {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} (missing : t.lookup codecId = none)
    (compressed uncompressed : Nat) (stored expanded : List UInt8) :
    ¬ SliceWith t codecId compressed uncompressed stored expanded :=
  fun h => Lossless.missing_not_decodes missing stored expanded h.2.2

theorem decodes_specified {expected : Nat} {codec : Payload.Codec} {input out : List UInt8}
    (h : Payload.Decodes expected codec input out) : Specified codec := by
  cases h <;> trivial

theorem payload_sound (bounds : Payload.Bounds) (codecId : Int) (input out : List UInt8)
    (h : Payload.decode bounds codecId input = .ok out) :
    SliceWith table codecId bounds.compressedSize bounds.expectedSize input out := by
  obtain ⟨codec, hid, dec, len, _, outlen, _⟩ := Payload.decode_sound h
  exact sliceWith_table_iff.mpr ⟨len, outlen, codec, hid, decodes_expands dec (decodes_specified dec)⟩

end Silmaril.Proofs.Formats.Parquet.PageBody.Collection
