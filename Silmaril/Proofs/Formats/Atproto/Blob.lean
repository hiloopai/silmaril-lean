module

public import Silmaril.Formats.Atproto.Blob.Defs
public import Silmaril.Formats.Cbor.Drisl.Cid.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Atproto.Blob

open Silmaril.Formats Silmaril.Formats.Atproto Silmaril.Formats.Cbor.Drisl

theorem ofModel_toModel {Link : Type} {cid : CidCodec Link} {blob : BlobRef Link}
    (wellFormed : blob.wellFormed cid = true) : BlobRef.ofModel? cid blob.toModel = some blob := by
  simp [BlobRef.ofModel?, BlobRef.ofEntries?, BlobRef.toModel, declaresBlob, member?,
    BlobRef.fields, wellFormed]

theorem wellFormed_of_ofModel {Link : Type} {cid : CidCodec Link} {value : OrderedATProto Link}
    {blob : BlobRef Link} (read : BlobRef.ofModel? cid value = some blob) : blob.wellFormed cid = true := by
  unfold BlobRef.ofModel? at read
  split at read
  · unfold BlobRef.ofEntries? at read
    split at read
    · split at read
      · simp only at read
        split at read
        · cases read; assumption
        · cases read
      · cases read
    · cases read
  · cases read

theorem blobRefs_toModel {Link : Type} {cid : CidCodec Link} {blob : BlobRef Link}
    (wellFormed : blob.wellFormed cid = true) : blobRefs? cid blob.toModel = some [blob] := by
  have read := ofModel_toModel wellFormed
  simp only [BlobRef.ofModel?, BlobRef.toModel] at read
  simp only [BlobRef.toModel, blobRefs?, read]
  simp [declaresBlob, member?]

theorem links_toModel {Link : Type} (blob : BlobRef Link) : links blob.toModel = [blob.ref] := by
  simp [links, BlobRef.toModel, RawSyn.scalars]

theorem rawSha256Cid_accepted (bytes : List UInt8) : CidProfile.dasl.accepts (rawSha256Cid bytes) = true := by
  simp [CidProfile.accepts, rawSha256Cid, cidOk, LinkRule.dasl, Crypto.SHA256.digest_length]

theorem ofBytes_isSome {mimeType : String} {bytes : List UInt8} (mime : mimeType ≠ "")
    (size : bytes.length < 2 ^ 63) : (BlobRef.ofBytes? mimeType bytes).isSome := by
  simp [BlobRef.ofBytes?, Cid.codec, rawSha256Cid_accepted, mime]
  simpa using size

theorem ofBytes_spec {mimeType : String} {bytes : List UInt8} {blob : BlobRef (Cid .dasl)}
    (made : BlobRef.ofBytes? mimeType bytes = some blob) :
    blob.wellFormed (Cid.codec .dasl) = true ∧ blob.describes (Cid.codec .dasl) bytes = true ∧
      blob.mimeType = mimeType := by
  simp only [BlobRef.ofBytes?, Cid.codec, rawSha256Cid_accepted, dite_true, Option.bind_eq_bind,
    Option.bind_some] at made
  split at made
  · rename_i guard
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at guard
    cases made
    refine ⟨?_, ?_, rfl⟩
    · simp [BlobRef.wellFormed, isRawCid, Cid.codec, rawSha256Cid, guard.2, Int64.le_iff_toInt_le,
        Int64.toInt_ofNat_of_lt guard.1]
    · simp [BlobRef.describes, Cid.codec, Int64.toInt_ofNat_of_lt guard.1]
  · cases made

end Silmaril.Proofs.Formats.Atproto.Blob
