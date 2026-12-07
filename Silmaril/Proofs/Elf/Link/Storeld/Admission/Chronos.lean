module

public import Silmaril.Elf.Link.Storeld.Admission.Chronos.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Wire.Thms
public import Silmaril.Formats.Mtc.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Admission.Chronos

open Silmaril.Formats
open Silmaril.Elf.Link
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Admission
open Silmaril.Elf.Link.Storeld.Admission.Chronos

/-! ## Wire format -/

theorem encode_length (entry : Entry) : entry.encode.length = 88 := by
  simp [Entry.encode, Wire.chronosTag_length, Wire.putRoot_length, Wire.putU64_length]

theorem decode_encode {entry : Entry} (fits : entry.Encodable) : Entry.decode entry.encode = some entry := by
  obtain ⟨root, policy, notBefore, notAfter⟩ := entry
  have tag : (Entry.encode ⟨root, policy, notBefore, notAfter⟩).take 8 = Wire.chronosTag := by
    simp only [Entry.encode, List.append_assoc]
    exact List.take_left' Wire.chronosTag_length
  have f1 := Wire.field_eq Wire.chronosTag (Wire.putRoot root)
    (policy.toList ++ Mtc.putU64 notBefore ++ Mtc.putU64 notAfter)
  have f2 := Wire.field_eq (Wire.chronosTag ++ Wire.putRoot root) policy.toList
    (Mtc.putU64 notBefore ++ Mtc.putU64 notAfter)
  have f3 := Wire.field_eq (Wire.chronosTag ++ Wire.putRoot root ++ policy.toList)
    (Mtc.putU64 notBefore) (Mtc.putU64 notAfter)
  have f4 := Wire.field_eq
    (Wire.chronosTag ++ Wire.putRoot root ++ policy.toList ++ Mtc.putU64 notBefore)
    (Mtc.putU64 notAfter) []
  simp only [List.length_append, Wire.chronosTag_length, Wire.putRoot_length, Vector.length_toList,
    Wire.putU64_length, List.append_assoc, List.append_nil] at f1 f2 f3 f4
  simp only [Entry.decode, encode_length, tag, and_self, ↓reduceIte]
  simp only [Entry.encode, List.append_assoc, f1, f2, f3, f4, Wire.getRoot_putRoot,
    Wire.ofBytes_toList, Wire.getU64_putU64 fits.1, Wire.getU64_putU64 fits.2]

theorem encode_inj {a b : Entry} (fitsA : a.Encodable) (fitsB : b.Encodable)
    (same : a.encode = b.encode) : a = b := by
  have h := decode_encode fitsA
  rw [same, decode_encode fitsB] at h
  exact (Option.some.inj h).symm

/-! ## Verification -/

theorem policyOk_iff {required : Option Mtc.Digest} {policy : Mtc.Digest} :
    PolicyOk required policy ↔ ∀ p, required = some p → policy = p := by
  cases required <;> simp [PolicyOk]

/-- `verify`'s refusal, without the certificate. -/
def reject (H : Mtc.HashFn) (store : TrustStore) (now : Nat) (rootSha256 : Storeld.Digest)
    (w : Witness) : Option Error :=
  if w.leafIndex < store.minimumIndex then some (.pruned w.leafIndex store.minimumIndex)
  else if store.Revoked w.leafIndex then some (.revoked w.leafIndex)
  else
    match store.landmarks[w.landmarkIdx]? with
    | none => some .unknownLandmark
    | some lm =>
      if lm.subtree.Valid then
        if w.entry.Encodable then
          if now < w.entry.notBefore then some .notYetValid
          else if w.entry.notAfter ≤ now then some .expired
          else if now < lm.issuedAt then some .futureLandmark
          else if store.maxLandmarkAge < now - lm.issuedAt then some .staleLandmark
          else if Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root then
            if w.entry.rootSha256 = rootSha256 then
              if PolicyOk store.requiredPolicy w.entry.policyId then none else some .policyMismatch
            else some .rootMismatch
          else some .badProof
        else some .unencodable
      else some .invalidSubtree

theorem refusal_verify (H : Mtc.HashFn) (store : TrustStore) (now : Nat)
    (rootSha256 : Storeld.Digest) (w : Witness) :
    refusal (verify H store now rootSha256 w) = reject H store now rootSha256 w := by
  unfold verify reject
  by_cases pruned : w.leafIndex < store.minimumIndex
  · simp only [pruned, ↓reduceDIte, ↓reduceIte]; rfl
  by_cases revoked : store.Revoked w.leafIndex
  · simp only [pruned, revoked, ↓reduceDIte, ↓reduceIte]; rfl
  simp only [pruned, revoked, ↓reduceDIte, ↓reduceIte]
  split <;> rename_i heq
  · simp [heq, refusal]
  · simp only [heq]
    split_ifs <;> rfl

theorem verify_ok {H : Mtc.HashFn} {store : TrustStore} {now : Nat} {rootSha256 : Storeld.Digest}
    {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) :
    cert.now = now ∧ cert.landmarkIdx = w.landmarkIdx ∧ cert.leafIndex = w.leafIndex ∧
      cert.entry = w.entry ∧ cert.proof = w.proof := by
  unfold verify at accepted
  by_cases pruned : w.leafIndex < store.minimumIndex
  · simp only [pruned, ↓reduceDIte] at accepted; cases accepted
  by_cases revoked : store.Revoked w.leafIndex
  · simp only [pruned, revoked, ↓reduceDIte] at accepted; cases accepted
  simp only [pruned, revoked, ↓reduceDIte] at accepted
  split at accepted
  · cases accepted
  · split_ifs at accepted
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem not_revoked {store : TrustStore} {index : Nat}
    (unrevoked : ∀ range ∈ store.revoked, ¬ range.Contains index) : ¬ store.Revoked index :=
  fun ⟨range, mem, hit⟩ => unrevoked range mem hit

theorem verify_of {H : Mtc.HashFn} {store : TrustStore} {now : Nat} {rootSha256 : Storeld.Digest}
    {w : Witness} {lm : Landmark} (unpruned : store.minimumIndex ≤ w.leafIndex)
    (unrevoked : ∀ range ∈ store.revoked, ¬ range.Contains w.leafIndex)
    (found : store.landmarks[w.landmarkIdx]? = some lm) (valid : lm.subtree.Valid)
    (encodable : w.entry.Encodable) (inWindow : w.entry.notBefore ≤ now ∧ now < w.entry.notAfter)
    (fresh : Fresh store.maxLandmarkAge now lm)
    (included : Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root)
    (rootMatches : w.entry.rootSha256 = rootSha256)
    (policyOk : PolicyOk store.requiredPolicy w.entry.policyId) :
    ∃ cert, verify H store now rootSha256 w = .ok cert := by
  have none : reject H store now rootSha256 w = none := by
    simp [reject, found, valid, encodable, included, rootMatches, policyOk, not_revoked unrevoked,
      Nat.not_lt.mpr unpruned, Nat.not_lt.mpr inWindow.1, Nat.not_le.mpr inWindow.2,
      Nat.not_lt.mpr fresh.1, Nat.not_lt.mpr fresh.2]
  rw [← refusal_verify, refusal_eq_none] at none
  exact none

/-- The facts of an accepted witness, about the witness itself. -/
theorem verify_facts {H : Mtc.HashFn} {store : TrustStore} {now : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) :
    store.minimumIndex ≤ w.leafIndex ∧ (∀ range ∈ store.revoked, ¬ range.Contains w.leafIndex) ∧
      store.landmarks[w.landmarkIdx]? = some cert.landmark ∧ cert.landmark.subtree.Valid ∧
      w.entry.Encodable ∧ (w.entry.notBefore ≤ now ∧ now < w.entry.notAfter) ∧
      Fresh store.maxLandmarkAge now cert.landmark ∧
      Mtc.verifyInclusion H cert.landmark.subtree w.leafIndex w.entry.encode w.proof =
        some cert.landmark.root ∧
      w.entry.rootSha256 = rootSha256 ∧ PolicyOk store.requiredPolicy w.entry.policyId := by
  obtain ⟨hn, hl, hi, he, hp⟩ := verify_ok accepted
  rw [← hn, ← hl, ← hi, ← he, ← hp]
  exact ⟨cert.unpruned, cert.unrevoked, cert.found, cert.valid, cert.encodable, cert.inWindow,
    cert.fresh, cert.included, cert.rootMatches, cert.policyOk⟩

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
      .ok cert := by
  obtain ⟨fits, root⟩ := pinned
  apply verify_of unpruned unrevoked found valid encodable inWindow fresh _ rootMatches policyOk
  rw [root]
  exact Mtc.verifyInclusion_complete H valid contains (by simpa using fits)
    (by simp [Witness.ofLog, logged])

theorem verify_sound_log {H : Mtc.HashFn} {store : TrustStore} {now : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256} {log : List Entry}
    (wellFormed : ∀ e ∈ log, e.Encodable) (honest : ∀ lm ∈ store.landmarks, lm.Matches H log)
    (accepted : verify H store now rootSha256 w = .ok cert) :
    (∃ lm, store.landmarks[w.landmarkIdx]? = some lm ∧ log[w.leafIndex]? = some w.entry ∧
      w.entry.rootSha256 = rootSha256 ∧ store.minimumIndex ≤ w.leafIndex ∧
      (∀ range ∈ store.revoked, ¬ range.Contains w.leafIndex) ∧
      w.entry.notBefore ≤ now ∧ now < w.entry.notAfter ∧
      lm.issuedAt ≤ now ∧ now - lm.issuedAt ≤ store.maxLandmarkAge ∧
      (∀ p, store.requiredPolicy = some p → w.entry.policyId = p)) ∨ Mtc.HashCollision H := by
  obtain ⟨unpruned, unrevoked, found, -, encodable, inWindow, fresh, included, rootMatches,
    policyOk⟩ := verify_facts accepted
  obtain ⟨fits, root⟩ := honest _ (List.mem_of_getElem? found)
  rw [root] at included
  rcases Mtc.verifyInclusion_sound included (by simpa using fits) with logged | collision
  · left
    rw [List.getElem?_map, Option.map_eq_some_iff] at logged
    obtain ⟨e, hl, he⟩ := logged
    have := encode_inj (wellFormed e (List.mem_of_getElem? hl)) encodable he
    subst this
    exact ⟨_, found, hl, rootMatches, unpruned, unrevoked, inWindow.1, inWindow.2, fresh.1, fresh.2,
      policyOk_iff.mp policyOk⟩
  · exact .inr collision

/-! ## The clock -/

theorem reject_at {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) :
    reject H store now' rootSha256 w =
      if now' < w.entry.notBefore then some .notYetValid
      else if w.entry.notAfter ≤ now' then some .expired
      else if now' < cert.landmark.issuedAt then some .futureLandmark
      else if store.maxLandmarkAge < now' - cert.landmark.issuedAt then some .staleLandmark
      else none := by
  obtain ⟨unpruned, unrevoked, found, valid, encodable, -, -, included, rootMatches, policyOk⟩ :=
    verify_facts accepted
  simp [reject, found, valid, encodable, included, rootMatches, policyOk, not_revoked unrevoked,
    Nat.not_lt.mpr unpruned]

theorem expired_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) (late : w.entry.notAfter ≤ now') :
    verify H store now' rootSha256 w = .error .expired := by
  have window := (verify_facts accepted).2.2.2.2.2.1
  rw [← refusal_eq_some, refusal_verify, reject_at accepted]
  simp [late, show ¬ now' < w.entry.notBefore by omega]

theorem notYetValid_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert) (early : now' < w.entry.notBefore) :
    verify H store now' rootSha256 w = .error .notYetValid := by
  rw [← refusal_eq_some, refusal_verify, reject_at accepted]
  simp [early]

theorem futureLandmark_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert)
    (inWindow : w.entry.notBefore ≤ now' ∧ now' < w.entry.notAfter)
    (future : now' < cert.landmark.issuedAt) :
    verify H store now' rootSha256 w = .error .futureLandmark := by
  rw [← refusal_eq_some, refusal_verify, reject_at accepted]
  simp [future, Nat.not_lt.mpr inWindow.1, Nat.not_le.mpr inWindow.2]

theorem staleLandmark_rejects {H : Mtc.HashFn} {store : TrustStore} {now now' : Nat}
    {rootSha256 : Storeld.Digest} {w : Witness} {cert : Cert H store rootSha256}
    (accepted : verify H store now rootSha256 w = .ok cert)
    (inWindow : w.entry.notBefore ≤ now' ∧ now' < w.entry.notAfter)
    (issued : cert.landmark.issuedAt ≤ now')
    (stale : store.maxLandmarkAge < now' - cert.landmark.issuedAt) :
    verify H store now' rootSha256 w = .error .staleLandmark := by
  rw [← refusal_eq_some, refusal_verify, reject_at accepted]
  simp [stale, Nat.not_lt.mpr inWindow.1, Nat.not_le.mpr inWindow.2, Nat.not_lt.mpr issued]

/-! ## Pruning and revocation -/

theorem prune_rejects (H : Mtc.HashFn) (store : TrustStore) (now : Nat) (rootSha256 : Storeld.Digest)
    {w : Witness} {minimum : Nat} (below : w.leafIndex < minimum) :
    verify H (store.prune minimum) now rootSha256 w = .error (.pruned w.leafIndex minimum) := by
  have pruned : w.leafIndex < (store.prune minimum).minimumIndex := below
  unfold verify
  simp only [pruned, ↓reduceDIte]
  rfl

theorem prune_preserves_above (H : Mtc.HashFn) (store : TrustStore) (now : Nat)
    (rootSha256 : Storeld.Digest) {w : Witness} {minimum : Nat}
    (raised : store.minimumIndex ≤ minimum) (above : minimum ≤ w.leafIndex) :
    refusal (verify H (store.prune minimum) now rootSha256 w) =
      refusal (verify H store now rootSha256 w) := by
  have kept : ¬ w.leafIndex < (store.prune minimum).minimumIndex := Nat.not_lt.mpr above
  have old : ¬ w.leafIndex < store.minimumIndex := Nat.not_lt.mpr (Nat.le_trans raised above)
  rw [refusal_verify, refusal_verify]
  simp only [reject, kept, old, ↓reduceIte]
  rfl

theorem revoked_revoke {store : TrustStore} {range : RevokedRange} {index : Nat} :
    (store.revoke range).Revoked index ↔ range.Contains index ∨ store.Revoked index := by
  simp [TrustStore.Revoked, TrustStore.revoke]

theorem revokeRange_rejects (H : Mtc.HashFn) (store : TrustStore) (now : Nat)
    (rootSha256 : Storeld.Digest) {w : Witness} {range : RevokedRange}
    (unpruned : store.minimumIndex ≤ w.leafIndex) (hit : range.Contains w.leafIndex) :
    verify H (store.revoke range) now rootSha256 w = .error (.revoked w.leafIndex) := by
  have kept : ¬ w.leafIndex < (store.revoke range).minimumIndex := Nat.not_lt.mpr unpruned
  have revoked : (store.revoke range).Revoked w.leafIndex := revoked_revoke.mpr (.inl hit)
  unfold verify
  simp only [kept, revoked, ↓reduceDIte]

theorem revokeRange_preserves_outside (H : Mtc.HashFn) (store : TrustStore) (now : Nat)
    (rootSha256 : Storeld.Digest) {w : Witness} {range : RevokedRange}
    (miss : ¬ range.Contains w.leafIndex) :
    refusal (verify H (store.revoke range) now rootSha256 w) =
      refusal (verify H store now rootSha256 w) := by
  rw [refusal_verify, refusal_verify]
  by_cases revoked : store.Revoked w.leafIndex
  · have revoked' : (store.revoke range).Revoked w.leafIndex := revoked_revoke.mpr (.inr revoked)
    simp only [reject, revoked, revoked', ↓reduceIte]
    rfl
  · have revoked' : ¬ (store.revoke range).Revoked w.leafIndex := by
      simp [revoked_revoke, miss, revoked]
    simp only [reject, revoked, revoked', ↓reduceIte]
    rfl

/-! ## Rotation -/

theorem rotate_spec {H : Mtc.HashFn} {store store' : TrustStore} {rotation : Rotation}
    (rotated : store.rotate H rotation = some store') :
    ∃ head, store.landmarks.getLast? = some head ∧ head.subtree.start = 0 ∧
      rotation.landmark.subtree.start = 0 ∧
      Mtc.verifyConsistency H head.subtree.stop rotation.landmark.subtree.stop head.root
        rotation.landmark.root rotation.consistency = true ∧
      store' = { store with landmarks := store.landmarks ++ [rotation.landmark] } := by
  unfold TrustStore.rotate at rotated
  split at rotated
  · cases rotated
  · rename_i head newest
    split_ifs at rotated with h
    cases rotated
    exact ⟨head, newest, h.1, h.2.1, h.2.2, rfl⟩

theorem map_encode_inj {xs ys : List Entry} (fitsX : ∀ e ∈ xs, e.Encodable)
    (fitsY : ∀ e ∈ ys, e.Encodable) (same : xs.map Entry.encode = ys.map Entry.encode) : xs = ys := by
  have decoded := congrArg (List.map Entry.decode) same
  have hx : xs.map (Entry.decode ∘ Entry.encode) = xs.map some :=
    List.map_congr_left fun e he => decode_encode (fitsX e he)
  have hy : ys.map (Entry.decode ∘ Entry.encode) = ys.map some :=
    List.map_congr_left fun e he => decode_encode (fitsY e he)
  rw [List.map_map, List.map_map, hx, hy] at decoded
  exact (List.map_inj_right fun _ _ h => Option.some.inj h).mp decoded

/-- A verified rotation extends the log: unless `H` has a collision, every index of the old
tree names the same entry in the new one. -/
theorem rotate_consistency_prefix {H : Mtc.HashFn} {store store' : TrustStore}
    {rotation : Rotation} {head : Landmark} {old new : List Entry}
    (rotated : store.rotate H rotation = some store') (newest : store.landmarks.getLast? = some head)
    (oldTree : head.subtree.stop = old.length ∧ head.root = Mtc.mth H (old.map Entry.encode))
    (newTree : rotation.landmark.subtree.stop = new.length ∧
      rotation.landmark.root = Mtc.mth H (new.map Entry.encode))
    (fitsOld : ∀ e ∈ old, e.Encodable) (fitsNew : ∀ e ∈ new, e.Encodable) :
    old <+: new ∨ Mtc.HashCollision H := by
  obtain ⟨head', newest', -, -, consistent, -⟩ := rotate_spec rotated
  rw [newest] at newest'
  cases newest'
  rw [oldTree.1, oldTree.2, newTree.1, newTree.2] at consistent
  rcases Mtc.verifyConsistency_prefix (old := old.map Entry.encode) (new := new.map Entry.encode)
      (by simpa using consistent) with grown | collision
  · left
    rw [List.prefix_iff_eq_take] at grown ⊢
    rw [List.length_map, ← List.map_take] at grown
    exact map_encode_inj fitsOld (fun e he => fitsNew e (List.mem_of_mem_take he)) grown
  · exact .inr collision

end Silmaril.Proofs.Elf.Link.Storeld.Admission.Chronos
