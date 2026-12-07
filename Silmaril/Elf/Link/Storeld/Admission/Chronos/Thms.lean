module

public import Silmaril.Elf.Link.Storeld.Admission.Chronos.Defs
public import Silmaril.Formats.Mtc.Thms
import Silmaril.Proofs.Elf.Link.Storeld.Admission.Chronos

/-!
# Chronos: theorems

* Wire format: `Entry.decode` inverts `Entry.encode`, which is injective on entries whose
  timestamps fit `uint64`.
* `verify_complete` and `verify_sound_log`: against landmarks that pin subtrees of a log, an
  accepted witness names an unpruned, unrevoked entry of the log for the given root, valid now,
  under a fresh landmark, unless the hash has a collision.
* The clock: `expired_rejects`, `notYetValid_rejects`, `futureLandmark_rejects` and
  `staleLandmark_rejects` reject a witness accepted at another time.
* Index operations: `prune_rejects`, `prune_preserves_above`, `revokeRange_rejects` and
  `revokeRange_preserves_outside` reject exactly the indices they name, reading no payload.
* `rotate_consistency_prefix`: a rotation extends the log, so indices stay put.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Chronos

open Silmaril.Formats

/-! ## Wire format -/

theorem Entry.encode_length (entry : Entry) : entry.encode.length = 88 :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.encode_length entry

theorem Entry.decode_encode {entry : Entry} (fits : entry.Encodable) :
    Entry.decode entry.encode = some entry :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.decode_encode fits

theorem Entry.encode_inj {a b : Entry} (fitsA : a.Encodable) (fitsB : b.Encodable)
    (same : a.encode = b.encode) : a = b :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.encode_inj fitsA fitsB same

/-! ## Verification -/

theorem policyOk_iff {required : Option Mtc.Digest} {policy : Mtc.Digest} :
    PolicyOk required policy ↔ ∀ p, required = some p → policy = p :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.policyOk_iff

/-- An accepted certificate is about the witness it accepted, at the time it was asked. -/
theorem verify_ok {H : Mtc.HashFn} {store : TrustStore} {now : Nat} {rootSha256 : Storeld.Digest}
    {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) :
    cert.now = now ∧ cert.landmarkIdx = w.landmarkIdx ∧ cert.leafIndex = w.leafIndex ∧
      cert.entry = w.entry ∧ cert.proof = w.proof :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.verify_ok accepted

/-- What an accepted witness establishes, stated about the witness. -/
theorem verify_facts {H : Mtc.HashFn} {store : TrustStore} {now : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) :
    store.minimumIndex ≤ w.leafIndex ∧ (∀ range ∈ store.revoked, ¬ range.Contains w.leafIndex) ∧
      store.landmarks[w.landmarkIdx]? = some cert.landmark ∧ cert.landmark.subtree.Valid ∧
      w.entry.Encodable ∧ (w.entry.notBefore ≤ now ∧ now < w.entry.notAfter) ∧
      Fresh store.maxLandmarkAge now cert.landmark ∧
      Mtc.verifyInclusion H cert.landmark.subtree w.leafIndex w.entry.encode w.proof =
        some cert.landmark.root ∧
      w.entry.rootSha256 = rootSha256 ∧ PolicyOk store.requiredPolicy w.entry.policyId :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.verify_facts accepted

/-- `verify` accepts exactly when every check passes. -/
theorem verify_of {H : Mtc.HashFn} {store : TrustStore} {now : Nat} {rootSha256 : Storeld.Digest}
    {w : Witness} {lm : Landmark} (unpruned : store.minimumIndex ≤ w.leafIndex)
    (unrevoked : ∀ range ∈ store.revoked, ¬ range.Contains w.leafIndex)
    (found : store.landmarks[w.landmarkIdx]? = some lm) (valid : lm.subtree.Valid)
    (encodable : w.entry.Encodable) (inWindow : w.entry.notBefore ≤ now ∧ now < w.entry.notAfter)
    (fresh : Fresh store.maxLandmarkAge now lm)
    (included : Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root)
    (rootMatches : w.entry.rootSha256 = rootSha256)
    (policyOk : PolicyOk store.requiredPolicy w.entry.policyId) :
    ∃ cert, verify H store now rootSha256 w = .ok cert :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.verify_of unpruned unrevoked found valid encodable
    inWindow fresh included rootMatches policyOk

theorem verify_complete (H : Mtc.HashFn) {store : TrustStore} {now : Nat} {log : List Entry}
    {landmarkIdx index : Nat} {lm : Landmark} {entry : Entry} {rootSha256 : Storeld.Digest}
    (found : store.landmarks[landmarkIdx]? = some lm) (valid : lm.subtree.Valid)
    (pinned : lm.Matches H log) (contains : lm.subtree.Contains index)
    (logged : log[index]? = some entry) (encodable : entry.Encodable)
    (rootMatches : entry.rootSha256 = rootSha256) (unpruned : store.minimumIndex ≤ index)
    (unrevoked : ∀ range ∈ store.revoked, ¬ range.Contains index)
    (inWindow : entry.notBefore ≤ now ∧ now < entry.notAfter)
    (fresh : Fresh store.maxLandmarkAge now lm)
    (policyOk : PolicyOk store.requiredPolicy entry.policyId) :
    ∃ cert, verify H store now rootSha256 (Witness.ofLog H log landmarkIdx lm.subtree index entry) =
      .ok cert :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.verify_complete H found valid pinned contains logged
    encodable rootMatches unpruned unrevoked inWindow fresh policyOk

/-- Against landmarks pinning subtrees of `log`, an accepted witness is an unpruned, unrevoked
entry of `log` for `rootSha256`, valid at `now`, under a landmark issued at most
`maxLandmarkAge` earlier, unless `H` has a collision. -/
theorem verify_sound_log {H : Mtc.HashFn} {store : TrustStore} {now : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256} {log : List Entry}
    (wellFormed : ∀ e ∈ log, e.Encodable) (honest : ∀ lm ∈ store.landmarks, lm.Matches H log)
    (accepted : verify H store now rootSha256 w = .ok cert) :
    (∃ lm, store.landmarks[w.landmarkIdx]? = some lm ∧ log[w.leafIndex]? = some w.entry ∧
      w.entry.rootSha256 = rootSha256 ∧ store.minimumIndex ≤ w.leafIndex ∧
      (∀ range ∈ store.revoked, ¬ range.Contains w.leafIndex) ∧
      w.entry.notBefore ≤ now ∧ now < w.entry.notAfter ∧
      lm.issuedAt ≤ now ∧ now - lm.issuedAt ≤ store.maxLandmarkAge ∧
      (∀ p, store.requiredPolicy = some p → w.entry.policyId = p)) ∨ Mtc.HashCollision H :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.verify_sound_log wellFormed honest accepted

/-! ## The clock

Each theorem starts from a witness accepted at some time `now` and changes only the time. -/

theorem expired_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) (late : w.entry.notAfter ≤ now') :
    verify H store now' rootSha256 w = .error .expired :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.expired_rejects accepted late

theorem notYetValid_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) (early : now' < w.entry.notBefore) :
    verify H store now' rootSha256 w = .error .notYetValid :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.notYetValid_rejects accepted early

theorem futureLandmark_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert)
    (inWindow : w.entry.notBefore ≤ now' ∧ now' < w.entry.notAfter)
    (future : now' < cert.landmark.issuedAt) :
    verify H store now' rootSha256 w = .error .futureLandmark :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.futureLandmark_rejects accepted inWindow future

theorem staleLandmark_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert)
    (inWindow : w.entry.notBefore ≤ now' ∧ now' < w.entry.notAfter)
    (issued : cert.landmark.issuedAt ≤ now')
    (stale : store.maxLandmarkAge < now' - cert.landmark.issuedAt) :
    verify H store now' rootSha256 w = .error .staleLandmark :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.staleLandmark_rejects accepted inWindow issued stale

/-! ## Pruning and revocation -/

theorem prune_rejects (H : Mtc.HashFn) (store : TrustStore) (now : Nat) (rootSha256 : Storeld.Digest)
    {w : Witness} {minimum : Nat} (below : w.leafIndex < minimum) :
    verify H (store.prune minimum) now rootSha256 w = .error (.pruned w.leafIndex minimum) :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.prune_rejects H store now rootSha256 below

theorem prune_preserves_above (H : Mtc.HashFn) (store : TrustStore) (now : Nat)
    (rootSha256 : Storeld.Digest) {w : Witness} {minimum : Nat}
    (raised : store.minimumIndex ≤ minimum) (above : minimum ≤ w.leafIndex) :
    refusal (verify H (store.prune minimum) now rootSha256 w) =
      refusal (verify H store now rootSha256 w) :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.prune_preserves_above H store now rootSha256 raised above

/-- A revoked index is rejected whatever entry and proof the witness carries. -/
theorem revokeRange_rejects (H : Mtc.HashFn) (store : TrustStore) (now : Nat)
    (rootSha256 : Storeld.Digest) {w : Witness} {range : RevokedRange}
    (unpruned : store.minimumIndex ≤ w.leafIndex) (hit : range.Contains w.leafIndex) :
    verify H (store.revoke range) now rootSha256 w = .error (.revoked w.leafIndex) :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.revokeRange_rejects H store now rootSha256 unpruned hit

theorem revokeRange_preserves_outside (H : Mtc.HashFn) (store : TrustStore) (now : Nat)
    (rootSha256 : Storeld.Digest) {w : Witness} {range : RevokedRange}
    (miss : ¬ range.Contains w.leafIndex) :
    refusal (verify H (store.revoke range) now rootSha256 w) =
      refusal (verify H store now rootSha256 w) :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.revokeRange_preserves_outside H store now rootSha256 miss

/-! ## Rotation -/

theorem rotate_spec {H : Mtc.HashFn} {store store' : TrustStore} {rotation : Rotation}
    (rotated : store.rotate H rotation = some store') :
    ∃ head, store.landmarks.getLast? = some head ∧ head.subtree.start = 0 ∧
      rotation.landmark.subtree.start = 0 ∧
      Mtc.verifyConsistency H head.subtree.stop rotation.landmark.subtree.stop head.root
        rotation.landmark.root rotation.consistency = true ∧
      store' = { store with landmarks := store.landmarks ++ [rotation.landmark] } :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.rotate_spec rotated

/-- A verified rotation from the tree head of `old` to that of `new` extends the log: every
index of `old` names the same entry in `new`, so revoked ranges keep their meaning, unless `H`
has a collision. -/
theorem rotate_consistency_prefix {H : Mtc.HashFn} {store store' : TrustStore}
    {rotation : Rotation} {head : Landmark} {old new : List Entry}
    (rotated : store.rotate H rotation = some store') (newest : store.landmarks.getLast? = some head)
    (oldTree : head.subtree.stop = old.length ∧ head.root = Mtc.mth H (old.map Entry.encode))
    (newTree : rotation.landmark.subtree.stop = new.length ∧
      rotation.landmark.root = Mtc.mth H (new.map Entry.encode))
    (fitsOld : ∀ e ∈ old, e.Encodable) (fitsNew : ∀ e ∈ new, e.Encodable) :
    old <+: new ∨ Mtc.HashCollision H :=
  Proofs.Elf.Link.Storeld.Admission.Chronos.rotate_consistency_prefix rotated newest oldTree newTree
    fitsOld fitsNew

end Silmaril.Elf.Link.Storeld.Admission.Chronos
