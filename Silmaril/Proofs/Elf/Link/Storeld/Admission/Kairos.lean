module

public import Silmaril.Elf.Link.Storeld.Admission.Kairos.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Wire.Thms
public import Silmaril.Formats.Mtc.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Admission.Kairos

open Silmaril.Formats
open Silmaril.Elf.Link
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Admission
open Silmaril.Elf.Link.Storeld.Admission.Kairos

/-! ## Wire format -/

theorem encode_length (entry : Entry) : entry.encode.length = 112 := by
  simp [Entry.encode, Wire.kairosTag_length, Wire.putRoot_length, Wire.putU64_length]

theorem decode_encode {entry : Entry} (fits : entry.Encodable) : Entry.decode entry.encode = some entry := by
  obtain ⟨root, claim, proof, epoch⟩ := entry
  have tag : (Entry.encode ⟨root, claim, proof, epoch⟩).take 8 = Wire.kairosTag := by
    simp only [Entry.encode, List.append_assoc]
    exact List.take_left' Wire.kairosTag_length
  have f1 := Wire.field_eq Wire.kairosTag (Wire.putRoot root)
    (claim.toList ++ proof.toList ++ Mtc.putU64 epoch)
  have f2 := Wire.field_eq (Wire.kairosTag ++ Wire.putRoot root) claim.toList
    (proof.toList ++ Mtc.putU64 epoch)
  have f3 := Wire.field_eq (Wire.kairosTag ++ Wire.putRoot root ++ claim.toList) proof.toList
    (Mtc.putU64 epoch)
  have f4 := Wire.field_eq (Wire.kairosTag ++ Wire.putRoot root ++ claim.toList ++ proof.toList)
    (Mtc.putU64 epoch) []
  simp only [List.length_append, Wire.kairosTag_length, Wire.putRoot_length, Vector.length_toList,
    Wire.putU64_length, List.append_assoc, List.append_nil] at f1 f2 f3 f4
  simp only [Entry.decode, encode_length, tag, and_self, ↓reduceIte]
  simp only [Entry.encode, List.append_assoc, f1, f2, f3, f4, Wire.getRoot_putRoot,
    Wire.ofBytes_toList, Wire.getU64_putU64 fits]

theorem encode_inj {a b : Entry} (fitsA : a.Encodable) (fitsB : b.Encodable)
    (same : a.encode = b.encode) : a = b := by
  have h := decode_encode fitsA
  rw [same, decode_encode fitsB] at h
  exact (Option.some.inj h).symm

/-! ## Verification -/

theorem claimOk_iff {required : Option Mtc.Digest} {claim : Mtc.Digest} :
    ClaimOk required claim ↔ ∀ c, required = some c → claim = c := by
  cases required <;> simp [ClaimOk]

/-- `verify`'s refusal, without the certificate. -/
def reject (H : Mtc.HashFn) (store : TrustStore) (rootSha256 : Storeld.Digest) (w : Witness) :
    Option Error :=
  if w.entry.checkerEpoch ∈ store.retiredEpochs then some (.retiredEpoch w.entry.checkerEpoch)
  else
    match store.landmarks[w.landmarkIdx]? with
    | none => some .unknownLandmark
    | some lm =>
      if lm.subtree.Valid then
        if w.entry.Encodable then
          if Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root then
            if w.entry.rootSha256 = rootSha256 then
              if ClaimOk store.requiredClaim w.entry.claimCid then none else some .claimMismatch
            else some .rootMismatch
          else some .badProof
        else some .unencodable
      else some .invalidSubtree

theorem refusal_verify (H : Mtc.HashFn) (store : TrustStore) (rootSha256 : Storeld.Digest)
    (w : Witness) : refusal (verify H store rootSha256 w) = reject H store rootSha256 w := by
  unfold verify reject
  split
  · rfl
  · split <;> rename_i heq
    · simp [heq, refusal]
    · simp only [heq]
      split_ifs <;> rfl

theorem verify_ok {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest} {w : Witness}
    {cert : Cert H store rootSha256} (accepted : verify H store rootSha256 w = .ok cert) :
    cert.landmarkIdx = w.landmarkIdx ∧ cert.leafIndex = w.leafIndex ∧ cert.entry = w.entry ∧
      cert.proof = w.proof := by
  unfold verify at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · split_ifs at accepted
      cases accepted
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem verify_of {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest} {w : Witness}
    {lm : Landmark} (live : w.entry.checkerEpoch ∉ store.retiredEpochs)
    (found : store.landmarks[w.landmarkIdx]? = some lm) (valid : lm.subtree.Valid)
    (encodable : w.entry.Encodable)
    (included : Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root)
    (rootMatches : w.entry.rootSha256 = rootSha256)
    (claimOk : ClaimOk store.requiredClaim w.entry.claimCid) :
    ∃ cert, verify H store rootSha256 w = .ok cert := by
  have none : reject H store rootSha256 w = none := by
    simp [reject, live, found, valid, encodable, included, rootMatches, claimOk]
  rw [← refusal_verify, refusal_eq_none] at none
  exact none

/-- The facts of an accepted witness, about the witness itself. -/
theorem verify_facts {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest}
    {w : Witness} {cert : Cert H store rootSha256} (accepted : verify H store rootSha256 w = .ok cert) :
    w.entry.checkerEpoch ∉ store.retiredEpochs ∧ store.landmarks[w.landmarkIdx]? = some cert.landmark ∧
      cert.landmark.subtree.Valid ∧ w.entry.Encodable ∧
      Mtc.verifyInclusion H cert.landmark.subtree w.leafIndex w.entry.encode w.proof =
        some cert.landmark.root ∧
      w.entry.rootSha256 = rootSha256 ∧ ClaimOk store.requiredClaim w.entry.claimCid := by
  obtain ⟨hl, hi, he, hp⟩ := verify_ok accepted
  rw [← hl, ← hi, ← he, ← hp]
  exact ⟨cert.live, cert.found, cert.valid, cert.encodable, cert.included, cert.rootMatches,
    cert.claimOk⟩

theorem verify_complete (H : Mtc.HashFn) {store : TrustStore} {log : List Entry}
    {landmarkIdx index : Nat} {lm : Landmark} {entry : Entry} {rootSha256 : Storeld.Digest}
    (found : store.landmarks[landmarkIdx]? = some lm) (valid : lm.subtree.Valid)
    (pinned : lm.Matches H log) (contains : lm.subtree.Contains index)
    (logged : log[index]? = some entry) (encodable : entry.Encodable)
    (rootMatches : entry.rootSha256 = rootSha256) (live : entry.checkerEpoch ∉ store.retiredEpochs)
    (claimOk : ClaimOk store.requiredClaim entry.claimCid) :
    ∃ cert, verify H store rootSha256 (Witness.ofLog H log landmarkIdx lm.subtree index entry) =
      .ok cert := by
  obtain ⟨fits, root⟩ := pinned
  apply verify_of live found valid encodable _ rootMatches claimOk
  rw [root]
  exact Mtc.verifyInclusion_complete H valid contains (by simpa using fits)
    (by simp [Witness.ofLog, logged])

theorem verify_sound_log {H : Mtc.HashFn} {store : TrustStore} {rootSha256 : Storeld.Digest}
    {w : Witness} {cert : Cert H store rootSha256} {log : List Entry}
    (wellFormed : ∀ e ∈ log, e.Encodable) (honest : ∀ lm ∈ store.landmarks, lm.Matches H log)
    (accepted : verify H store rootSha256 w = .ok cert) :
    (log[w.leafIndex]? = some w.entry ∧ w.entry.rootSha256 = rootSha256 ∧
      w.entry.checkerEpoch ∉ store.retiredEpochs ∧
      (∀ c, store.requiredClaim = some c → w.entry.claimCid = c)) ∨ Mtc.HashCollision H := by
  obtain ⟨live, found, -, encodable, included, rootMatches, claimOk⟩ := verify_facts accepted
  obtain ⟨fits, root⟩ := honest _ (List.mem_of_getElem? found)
  rw [root] at included
  rcases Mtc.verifyInclusion_sound included (by simpa using fits) with logged | collision
  · left
    rw [List.getElem?_map, Option.map_eq_some_iff] at logged
    obtain ⟨e, hl, he⟩ := logged
    have := encode_inj (wellFormed e (List.mem_of_getElem? hl)) encodable he
    subst this
    exact ⟨hl, rootMatches, live, claimOk_iff.mp claimOk⟩
  · exact .inr collision

/-! ## Retiring epochs -/

theorem retireEpoch_rejects (H : Mtc.HashFn) (store : TrustStore) (rootSha256 : Storeld.Digest)
    {w : Witness} {epoch : Nat} (checked : w.entry.checkerEpoch = epoch) :
    verify H (store.retire epoch) rootSha256 w = .error (.retiredEpoch epoch) := by
  subst checked
  simp [verify, TrustStore.retire]

theorem retireEpoch_preserves_other (H : Mtc.HashFn) (store : TrustStore)
    (rootSha256 : Storeld.Digest) {w : Witness} {epoch : Nat} (other : w.entry.checkerEpoch ≠ epoch) :
    refusal (verify H (store.retire epoch) rootSha256 w) = refusal (verify H store rootSha256 w) := by
  rw [refusal_verify, refusal_verify]
  by_cases retired : w.entry.checkerEpoch ∈ store.retiredEpochs
  · simp [reject, TrustStore.retire, retired]
  · simp only [reject, TrustStore.retire, List.mem_cons, other, retired, or_self, ↓reduceIte]
    rfl

/-! ## Coalescing -/

theorem verifySubtree_valid {H : Mtc.HashFn} {inner outer : Mtc.Subtree} {innerRoot outerRoot : Mtc.Digest}
    {proof : List Mtc.Digest} (accepted : Mtc.verifySubtree H inner outer innerRoot proof = some outerRoot) :
    outer.Valid := by
  unfold Mtc.verifySubtree at accepted
  split_ifs at accepted with h
  exact h.2.1

theorem coalesce_spec {H : Mtc.HashFn} {store store' : TrustStore} {innerIdx outerIdx : Nat}
    {outer : Landmark} {coalesceProof : List Mtc.Digest}
    (coalesced : store.coalesce H innerIdx outer coalesceProof = some (store', outerIdx)) :
    (∃ inner, store.landmarks[innerIdx]? = some inner ∧
      Mtc.verifySubtree H inner.subtree outer.subtree inner.root coalesceProof = some outer.root) ∧
    store'.landmarks[outerIdx]? = some outer ∧ store'.retiredEpochs = store.retiredEpochs ∧
    store'.requiredClaim = store.requiredClaim ∧
    ∀ (i : Nat) (lm : Landmark), store.landmarks[i]? = some lm → store'.landmarks[i]? = some lm := by
  unfold TrustStore.coalesce at coalesced
  split at coalesced
  · cases coalesced
  · rename_i inner found
    split_ifs at coalesced with sub
    refine ⟨⟨inner, found, sub⟩, ?_⟩
    split at coalesced
    · rename_i j hj
      cases coalesced
      obtain ⟨hlt, hbeq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      refine ⟨?_, rfl, rfl, fun _ _ h => h⟩
      simpa [List.getElem?_eq_getElem hlt] using hbeq
    · cases coalesced
      refine ⟨by simp, rfl, rfl, fun i lm h => ?_⟩
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp h
      rw [List.getElem?_append_left hi]
      exact h

/-- Coalescing keeps every witness into the inner landmark acceptable once it is moved to the
coalesced one: its old proof is extended, not recomputed. -/
theorem coalesce_preserves_verify {H : Mtc.HashFn} {store store' : TrustStore}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    {innerIdx outerIdx : Nat} {outer : Landmark} {coalesceProof : List Mtc.Digest}
    (accepted : verify H store rootSha256 w = .ok cert) (points : w.landmarkIdx = innerIdx)
    (coalesced : store.coalesce H innerIdx outer coalesceProof = some (store', outerIdx)) :
    ∃ cert', verify H store' rootSha256 (w.coalesce outerIdx coalesceProof) = .ok cert' := by
  obtain ⟨live, found, -, encodable, included, rootMatches, claimOk⟩ := verify_facts accepted
  obtain ⟨⟨inner, hinner, sub⟩, found', retired, claim, -⟩ := coalesce_spec coalesced
  rw [points, hinner] at found
  cases found
  exact verify_of (w := w.coalesce outerIdx coalesceProof) (lm := outer) (by rwa [retired])
    found' (verifySubtree_valid sub) encodable (Mtc.verifyInclusion_compose included sub)
    rootMatches (by rwa [claim])

/-- Coalescing adds at most one landmark, so every accepted witness stays acceptable as is. -/
theorem coalesce_preserves_unmapped {H : Mtc.HashFn} {store store' : TrustStore}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    {innerIdx outerIdx : Nat} {outer : Landmark} {coalesceProof : List Mtc.Digest}
    (accepted : verify H store rootSha256 w = .ok cert)
    (coalesced : store.coalesce H innerIdx outer coalesceProof = some (store', outerIdx)) :
    ∃ cert', verify H store' rootSha256 w = .ok cert' := by
  obtain ⟨live, found, valid, encodable, included, rootMatches, claimOk⟩ := verify_facts accepted
  obtain ⟨-, -, retired, claim, kept⟩ := coalesce_spec coalesced
  exact verify_of (by rwa [retired]) (kept _ _ found) valid encodable included rootMatches
    (by rwa [claim])

end Silmaril.Proofs.Elf.Link.Storeld.Admission.Kairos
