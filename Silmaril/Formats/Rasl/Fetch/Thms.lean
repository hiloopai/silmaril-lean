module

public import Silmaril.Formats.Rasl.Fetch.Defs
import Silmaril.Proofs.Formats.Rasl.Fetch

/-! RASL retrieval is self-certifying: over any network, whatever it returns hashes to the
requested CID. -/

@[expose] public section

namespace Silmaril.Formats.Rasl

open Silmaril.Formats.Cbor.Drisl

/-- **Self-certification.** For every network, returned data has the requested CID. -/
theorem Fetch.cid_eq {net : Network} {cid : Cid .dasl} {hints : List Hint} {result : Retrieved}
    (h : Fetch net cid hints result) : cidOf (cidCodecByte cid) result.data = cid.val :=
  Proofs.Formats.Rasl.Fetch.cid_eq h

/-- Results for one CID agree on their SHA-256 digest, whatever the networks and hints. Equal
data would need SHA-256 to be collision-free, which is not assumed. -/
theorem Fetch.digest_eq {net net' : Network} {cid : Cid .dasl} {hints hints' : List Hint}
    {result result' : Retrieved} (h : Fetch net cid hints result)
    (h' : Fetch net' cid hints' result') :
    Crypto.SHA256.digest result.data = Crypto.SHA256.digest result'.data :=
  Proofs.Formats.Rasl.Fetch.digest_eq h h'

/-- The result is `application/octet-stream`. -/
theorem Fetch.mediaType {net : Network} {cid : Cid .dasl} {hints : List Hint} {result : Retrieved}
    (h : Fetch net cid hints result) : result.mediaType = "application/octet-stream" := by
  cases h; rfl

/-- More hints admit more results. -/
theorem Fetch.mono {net : Network} {cid : Cid .dasl} {hints hints' : List Hint}
    {result : Retrieved} (sub : hints ⊆ hints') (h : Fetch net cid hints result) :
    Fetch net cid hints' result := by
  cases h with | mk mem reach ok => exact .mk (sub mem) reach ok

/-- With no hints, nothing is retrieved. -/
theorem Fetch.not_nil {net : Network} {cid : Cid .dasl} {result : Retrieved} :
    ¬ Fetch net cid [] result := by
  rintro ⟨mem⟩; cases mem

/-- **AT Protocol blobs.** Data retrieved for a blob reference's `raw` CID is the blob's CID
bytes in atproto's sense (`Atproto.rawSha256Cid`, the check of `BlobRef.describes`). -/
theorem Fetch.blob {net : Network} {blob : Formats.Atproto.BlobRef (Cid .dasl)}
    {hints : List Hint} {result : Retrieved}
    (raw : Formats.Atproto.isRawCid (Cid.codec .dasl) blob.ref = true)
    (h : Fetch net blob.ref hints result) :
    Formats.Atproto.rawSha256Cid result.data = (Cid.codec .dasl).bytes blob.ref :=
  Proofs.Formats.Rasl.Fetch.blob raw h

/-- Data verifies against its own raw CID. -/
theorem verifies_rawCid (data : List UInt8) : verifies (rawCid data) data = true :=
  Proofs.Formats.Rasl.Fetch.verifies_rawCid data

end Silmaril.Formats.Rasl
