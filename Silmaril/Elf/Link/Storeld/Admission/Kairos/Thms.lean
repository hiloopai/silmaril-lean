module

public import Silmaril.Elf.Link.Storeld.Admission.Kairos.Defs
public import Silmaril.Formats.Mtc.Thms
import Silmaril.Proofs.Elf.Link.Storeld.Admission.Kairos

/-!
# Kairos: theorems

* Wire format: `Entry.decode` inverts `Entry.encode`, which is injective on entries whose epoch
  fits `uint64`.
* `verify_complete` and `verify_sound_log`: against landmarks that pin subtrees of a log, an
  accepted witness names an entry of the log for the given root, with a live checker epoch and
  the required claim, unless the hash has a collision.
* `retireEpoch_rejects` and `retireEpoch_preserves_other`: retiring an epoch rejects exactly the
  witnesses checked in it.
* `coalesce_preserves_verify` and `coalesce_preserves_unmapped`: coalescing keeps every accepted
  witness acceptable, moved to the coalesced landmark or as it is.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Kairos

open Silmaril.Formats

/-! ## Wire format -/

theorem Entry.encode_length (entry : Entry) : entry.encode.length = 112 :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.encode_length entry

theorem Entry.decode_encode {entry : Entry} (fits : entry.Encodable) :
    Entry.decode entry.encode = some entry :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.decode_encode fits

theorem Entry.encode_inj {a b : Entry} (fitsA : a.Encodable) (fitsB : b.Encodable)
    (same : a.encode = b.encode) : a = b :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.encode_inj fitsA fitsB same

/-! ## Verification -/

theorem claimOk_iff {required : Option Mtc.Digest} {claim : Mtc.Digest} :
    ClaimOk required claim ↔ ∀ c, required = some c → claim = c :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.claimOk_iff

/-- An accepted certificate is about the witness it accepted. -/
theorem verify_ok {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest}
    {w : Witness} {cert : Cert H store rootSha256} (accepted : verify H store rootSha256 w = .ok cert) :
    cert.landmarkIdx = w.landmarkIdx ∧ cert.leafIndex = w.leafIndex ∧ cert.entry = w.entry ∧
      cert.proof = w.proof :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.verify_ok accepted

/-- What an accepted witness establishes, stated about the witness. -/
theorem verify_facts {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest}
    {w : Witness} {cert : Cert H store rootSha256} (accepted : verify H store rootSha256 w = .ok cert) :
    w.entry.checkerEpoch ∉ store.retiredEpochs ∧ store.landmarks[w.landmarkIdx]? = some cert.landmark ∧
      cert.landmark.subtree.Valid ∧ w.entry.Encodable ∧
      Mtc.verifyInclusion H cert.landmark.subtree w.leafIndex w.entry.encode w.proof =
        some cert.landmark.root ∧
      w.entry.rootSha256 = rootSha256 ∧ ClaimOk store.requiredClaim w.entry.claimCid :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.verify_facts accepted

/-- `verify` accepts exactly when every check passes. -/
theorem verify_of {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest} {w : Witness}
    {lm : Landmark} (live : w.entry.checkerEpoch ∉ store.retiredEpochs)
    (found : store.landmarks[w.landmarkIdx]? = some lm) (valid : lm.subtree.Valid)
    (encodable : w.entry.Encodable)
    (included : Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root)
    (rootMatches : w.entry.rootSha256 = rootSha256)
    (claimOk : ClaimOk store.requiredClaim w.entry.claimCid) :
    ∃ cert, verify H store rootSha256 w = .ok cert :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.verify_of live found valid encodable included
    rootMatches claimOk

theorem verify_complete (H : Mtc.HashFn) {store : TrustStore} {log : List Entry}
    {landmarkIdx index : Nat} {lm : Landmark} {entry : Entry} {rootSha256 : Storeld.Digest}
    (found : store.landmarks[landmarkIdx]? = some lm) (valid : lm.subtree.Valid)
    (pinned : lm.Matches H log) (contains : lm.subtree.Contains index)
    (logged : log[index]? = some entry) (encodable : entry.Encodable)
    (rootMatches : entry.rootSha256 = rootSha256) (live : entry.checkerEpoch ∉ store.retiredEpochs)
    (claimOk : ClaimOk store.requiredClaim entry.claimCid) :
    ∃ cert, verify H store rootSha256 (Witness.ofLog H log landmarkIdx lm.subtree index entry) =
      .ok cert :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.verify_complete H found valid pinned contains logged
    encodable rootMatches live claimOk

/-- Against landmarks pinning subtrees of `log`, an accepted witness is an entry of `log` for
`rootSha256`, checked in a live epoch, with the required claim, unless `H` has a collision. -/
theorem verify_sound_log {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest}
    {w : Witness} {cert : Cert H store rootSha256} {log : List Entry}
    (wellFormed : ∀ e ∈ log, e.Encodable) (honest : ∀ lm ∈ store.landmarks, lm.Matches H log)
    (accepted : verify H store rootSha256 w = .ok cert) :
    (log[w.leafIndex]? = some w.entry ∧ w.entry.rootSha256 = rootSha256 ∧
      w.entry.checkerEpoch ∉ store.retiredEpochs ∧
      (∀ c, store.requiredClaim = some c → w.entry.claimCid = c)) ∨ Mtc.HashCollision H :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.verify_sound_log wellFormed honest accepted

/-! ## Retiring epochs -/

theorem retireEpoch_rejects (H : Mtc.HashFn) (store : TrustStore) (rootSha256 : Storeld.Digest)
    {w : Witness} {epoch : Nat} (checked : w.entry.checkerEpoch = epoch) :
    verify H (store.retire epoch) rootSha256 w = .error (.retiredEpoch epoch) :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.retireEpoch_rejects H store rootSha256 checked

theorem retireEpoch_preserves_other (H : Mtc.HashFn) (store : TrustStore)
    (rootSha256 : Storeld.Digest) {w : Witness} {epoch : Nat} (other : w.entry.checkerEpoch ≠ epoch) :
    refusal (verify H (store.retire epoch) rootSha256 w) = refusal (verify H store rootSha256 w) :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.retireEpoch_preserves_other H store rootSha256 other

/-! ## Coalescing -/

theorem coalesce_spec {H : Mtc.HashFn} {store store' : TrustStore} {innerIdx outerIdx : Nat}
    {outer : Landmark} {coalesceProof : List Mtc.Digest}
    (coalesced : store.coalesce H innerIdx outer coalesceProof = some (store', outerIdx)) :
    (∃ inner, store.landmarks[innerIdx]? = some inner ∧
      Mtc.verifySubtree H inner.subtree outer.subtree inner.root coalesceProof = some outer.root) ∧
    store'.landmarks[outerIdx]? = some outer ∧ store'.retiredEpochs = store.retiredEpochs ∧
    store'.requiredClaim = store.requiredClaim ∧
    ∀ (i : Nat) (lm : Landmark), store.landmarks[i]? = some lm → store'.landmarks[i]? = some lm :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.coalesce_spec coalesced

/-- A witness into the inner landmark, extended by the containment proof, is accepted under
the coalesced landmark: no historical proof is recomputed (`Mtc.verifyInclusion_compose`). -/
theorem coalesce_preserves_verify {H : Mtc.HashFn} {store store' : TrustStore}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    {innerIdx outerIdx : Nat} {outer : Landmark} {coalesceProof : List Mtc.Digest}
    (accepted : verify H store rootSha256 w = .ok cert) (points : w.landmarkIdx = innerIdx)
    (coalesced : store.coalesce H innerIdx outer coalesceProof = some (store', outerIdx)) :
    ∃ cert', verify H store' rootSha256 (w.coalesce outerIdx coalesceProof) = .ok cert' :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.coalesce_preserves_verify accepted points coalesced

theorem coalesce_preserves_unmapped {H : Mtc.HashFn} {store store' : TrustStore}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    {innerIdx outerIdx : Nat} {outer : Landmark} {coalesceProof : List Mtc.Digest}
    (accepted : verify H store rootSha256 w = .ok cert)
    (coalesced : store.coalesce H innerIdx outer coalesceProof = some (store', outerIdx)) :
    ∃ cert', verify H store' rootSha256 w = .ok cert' :=
  Proofs.Elf.Link.Storeld.Admission.Kairos.coalesce_preserves_unmapped accepted coalesced

end Silmaril.Elf.Link.Storeld.Admission.Kairos
