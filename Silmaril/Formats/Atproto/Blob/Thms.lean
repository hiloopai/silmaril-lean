module

public import Silmaril.Formats.Atproto.Blob.Defs
import Silmaril.Proofs.Formats.Atproto.Blob

@[expose] public section

namespace Silmaril.Formats.Atproto

open Silmaril.Formats.Cbor.Drisl

/-- The written node reads back as the same reference. -/
theorem BlobRef.ofModel_toModel {Link : Type} {cid : CidCodec Link} {blob : BlobRef Link}
    (wellFormed : blob.wellFormed cid = true) : BlobRef.ofModel? cid blob.toModel = some blob :=
  Proofs.Formats.Atproto.Blob.ofModel_toModel wellFormed

/-- Every reference the reader accepts is well-formed, and is written back as the canonical node
(dropping any ignored `$` extension fields). -/
theorem BlobRef.wellFormed_of_ofModel {Link : Type} {cid : CidCodec Link} {value : OrderedATProto Link}
    {blob : BlobRef Link} (read : BlobRef.ofModel? cid value = some blob) : blob.wellFormed cid = true :=
  Proofs.Formats.Atproto.Blob.wellFormed_of_ofModel read

theorem BlobRef.ofModel_toModel_of_ofModel {Link : Type} {cid : CidCodec Link}
    {value : OrderedATProto Link} {blob : BlobRef Link} (read : BlobRef.ofModel? cid value = some blob) :
    BlobRef.ofModel? cid blob.toModel = some blob :=
  BlobRef.ofModel_toModel (BlobRef.wellFormed_of_ofModel read)

/-- A written reference is the only blob its node contains, -/
theorem BlobRef.blobRefs_toModel {Link : Type} {cid : CidCodec Link} {blob : BlobRef Link}
    (wellFormed : blob.wellFormed cid = true) : blobRefs? cid blob.toModel = some [blob] :=
  Proofs.Formats.Atproto.Blob.blobRefs_toModel wellFormed

/-- and its only link is the blob's CID. -/
theorem BlobRef.links_toModel {Link : Type} (blob : BlobRef Link) : links blob.toModel = [blob.ref] :=
  Proofs.Formats.Atproto.Blob.links_toModel blob

/-- The blessed blob CID of any bytes is a DASL CID. -/
theorem rawSha256Cid_dasl (bytes : List UInt8) : CidProfile.dasl.accepts (rawSha256Cid bytes) = true :=
  Proofs.Formats.Atproto.Blob.rawSha256Cid_accepted bytes

/-- Any bytes shorter than `2^63` with a nonempty MIME type have a reference, -/
theorem BlobRef.ofBytes_isSome {mimeType : String} {bytes : List UInt8} (mime : mimeType ≠ "")
    (size : bytes.length < 2 ^ 63) : (BlobRef.ofBytes? mimeType bytes).isSome :=
  Proofs.Formats.Atproto.Blob.ofBytes_isSome mime size

/-- which is well-formed, describes those bytes, and keeps the given MIME type. -/
theorem BlobRef.ofBytes_spec {mimeType : String} {bytes : List UInt8} {blob : BlobRef (Cid .dasl)}
    (made : BlobRef.ofBytes? mimeType bytes = some blob) :
    blob.wellFormed (Cid.codec .dasl) = true ∧ blob.describes (Cid.codec .dasl) bytes = true ∧
      blob.mimeType = mimeType :=
  Proofs.Formats.Atproto.Blob.ofBytes_spec made

end Silmaril.Formats.Atproto
