module

public import Silmaril.Formats.Rasl.Fetch.Defs

@[expose] public section

/-! Self-certification of RASL retrieval, for every network. -/

namespace Silmaril.Proofs.Formats.Rasl.Fetch

open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Rasl

theorem cid_eq {net : Network} {cid : Cid .dasl} {hints : List Hint} {result : Retrieved}
    (h : Fetch net cid hints result) : cidOf (cidCodecByte cid) result.data = cid.val := by
  cases h with
  | mk _ _ verified => exact beq_iff_eq.mp verified

theorem digest_eq {net net' : Network} {cid : Cid .dasl} {hints hints' : List Hint}
    {result result' : Retrieved} (h : Fetch net cid hints result)
    (h' : Fetch net' cid hints' result') :
    Crypto.SHA256.digest result.data = Crypto.SHA256.digest result'.data := by
  have e := (cid_eq h).trans (cid_eq h').symm
  exact List.append_cancel_left e

theorem blob {net : Network} {blob : Formats.Atproto.BlobRef (Cid .dasl)} {hints : List Hint}
    {result : Retrieved} (raw : Formats.Atproto.isRawCid (Cid.codec .dasl) blob.ref = true)
    (h : Fetch net blob.ref hints result) :
    Formats.Atproto.rawSha256Cid result.data = (Cid.codec .dasl).bytes blob.ref := by
  have codec : cidCodecByte blob.ref = 0x55 := by
    unfold Formats.Atproto.isRawCid at raw
    unfold cidCodecByte
    split at raw
    · rename_i rest same
      simp only [Cid.codec] at same
      simp [same]
    · cases raw
  have := cid_eq h
  rw [codec] at this
  exact this

theorem verifies_rawCid (data : List UInt8) : verifies (rawCid data) data = true := by
  simp [verifies, rawCid, cidCodecByte, cidOf]

end Silmaril.Proofs.Formats.Rasl.Fetch
