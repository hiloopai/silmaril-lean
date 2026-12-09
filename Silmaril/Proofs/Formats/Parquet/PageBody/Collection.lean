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

theorem v2Codec_zero (isCompressed : Option Bool) : ScalarPage.v2Codec 0 isCompressed = 0 := by
  unfold ScalarPage.v2Codec; split <;> rfl

theorem sliceWith_of_codecSlice_zero {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {compressed uncompressed : Nat} {stored expanded : List UInt8}
    (h : CodecSlice 0 compressed uncompressed stored expanded) :
    SliceWith t 0 compressed uncompressed stored expanded := by
  obtain ⟨len, elen, codec, hid, ex⟩ := h
  simp only [Payload.Codec.ofId, Option.some.injEq] at hid
  subst hid
  have : expanded = stored := ex
  subst this
  exact ⟨len, elen, admits expanded⟩

theorem holdsWith_of_holds_zero {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {sizes : ScalarPage.Sizes} {version : ScalarPage.Version} {stored : List UInt8} :
    ∀ {e : Expanded}, Holds 0 sizes version stored e → HoldsWith t 0 sizes version stored e
  | .v1 _, ⟨hv, hs⟩ => ⟨hv, sliceWith_of_codecSlice_zero admits hs⟩
  | .v2 _ _, ⟨n, r, rb, db, ic, hv, h1, h2, h3, enc, he, hs⟩ => by
    rw [v2Codec_zero] at hs
    exact ⟨n, r, rb, db, ic, hv, h1, h2, h3, enc, he, by rw [v2Codec_zero]; exact sliceWith_of_codecSlice_zero admits hs⟩

theorem table_admits_identity (s : List UInt8) : table.Decodes 0 s s :=
  ⟨_, rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.PageBody.Collection
