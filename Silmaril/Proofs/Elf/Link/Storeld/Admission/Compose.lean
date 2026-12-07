module

public import Silmaril.Elf.Link.Storeld.Admission.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Kairos.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Chronos.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Wire.Thms
public import Silmaril.Elf.Link.Storeld.Preflight.Thms
public import Silmaril.Elf.Link.Storeld.SysLoader.Sha256

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Admission

open Silmaril.Formats
open Silmaril.Elf.Link
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Admission
open Silmaril.Process.LPS
open SysLoader (DigestFn)

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
  {H : Mtc.HashFn} {kairosStore : Kairos.TrustStore} {kairosWitness : Kairos.Witness}
  {chronosStore : Chronos.TrustStore} {now : Nat} {chronosWitness : Chronos.Witness}

/-! ## Wire format -/

theorem kairos_ne_chronos_bytes (k : Kairos.Entry) (c : Chronos.Entry) : k.encode ≠ c.encode := by
  simp [Kairos.Entry.encode, Chronos.Entry.encode, Wire.kairosTag, Wire.chronosTag]

theorem chronos_decode_kairos (k : Kairos.Entry) : Chronos.Entry.decode k.encode = none := by
  simp [Chronos.Entry.decode, Kairos.Entry.encode_length]

theorem kairos_decode_chronos (c : Chronos.Entry) : Kairos.Entry.decode c.encode = none := by
  simp [Kairos.Entry.decode, Chronos.Entry.encode_length]

/-! ## SHA-256 in both byte orders -/

theorem valueLE_map (bytes : List UInt8) :
    Silmaril.X86.Link.Blob.valueLE (bytes.map UInt8.toBitVec) = Mtc.leNat bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih => simp [Silmaril.X86.Link.Blob.valueLE, Mtc.leNat, ih]

theorem sha256_eq_sha256Hash (bytes : List Byte) :
    SysLoader.sha256 bytes = (Mtc.sha256Hash (bytes.map UInt8.ofBitVec)).toBitVecLE := by
  simp only [SysLoader.sha256, Mtc.Digest.toBitVecLE, Mtc.sha256Hash_toList, valueLE_map]

/-! ## The composition -/

theorem check_ok {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) :
    Preflight.check digest fs root pin = .ok cert.preflight ∧
      Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos ∧
      Chronos.verify H chronosStore now cert.preflight.rootDigest chronosWitness = .ok cert.chronos := by
  unfold check at accepted
  cases hp : Preflight.check digest fs root pin with
  | error e => simp [hp, Except.mapError, bind, Except.bind] at accepted
  | ok pc =>
    cases hk : Kairos.verify H kairosStore pc.rootDigest kairosWitness with
    | error e => simp [hp, hk, Except.mapError, bind, Except.bind] at accepted
    | ok kc =>
      cases hc : Chronos.verify H chronosStore now pc.rootDigest chronosWitness with
      | error e => simp [hp, hk, hc, Except.mapError, bind, Except.bind] at accepted
      | ok cc =>
        simp only [hp, hk, hc, Except.mapError, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at accepted
        subst accepted
        exact ⟨rfl, hk, hc⟩

theorem check_eq {pc : Preflight.PreflightCert digest fs root pin}
    (preflight : Preflight.check digest fs root pin = .ok pc) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      match Kairos.verify H kairosStore pc.rootDigest kairosWitness with
      | .error e => .error (.kairos e)
      | .ok kc =>
        match Chronos.verify H chronosStore now pc.rootDigest chronosWitness with
        | .error e => .error (.chronos e)
        | .ok cc => .ok ⟨pc, kc, cc⟩ := by
  cases hk : Kairos.verify H kairosStore pc.rootDigest kairosWitness with
  | error e => simp [check, preflight, hk, Except.mapError, bind, Except.bind]
  | ok kc =>
    cases hc : Chronos.verify H chronosStore now pc.rootDigest chronosWitness with
    | error e => simp [check, preflight, hk, hc, Except.mapError, bind, Except.bind]
    | ok cc => simp [check, preflight, hk, hc, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem check_of {pc : Preflight.PreflightCert digest fs root pin}
    {kc : Kairos.Cert H kairosStore pc.rootDigest} {cc : Chronos.Cert H chronosStore pc.rootDigest}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (kairos : Kairos.verify H kairosStore pc.rootDigest kairosWitness = .ok kc)
    (chronos : Chronos.verify H chronosStore now pc.rootDigest chronosWitness = .ok cc) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok ⟨pc, kc, cc⟩ := by
  rw [check_eq preflight, kairos, chronos]

theorem check_kairos_error {pc : Preflight.PreflightCert digest fs root pin} {e : Kairos.Error}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (kairos : Kairos.verify H kairosStore pc.rootDigest kairosWitness = .error e) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .error (.kairos e) := by
  rw [check_eq preflight, kairos]

theorem check_chronos_error {pc : Preflight.PreflightCert digest fs root pin}
    {kc : Kairos.Cert H kairosStore pc.rootDigest} {e : Chronos.Error}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (kairos : Kairos.verify H kairosStore pc.rootDigest kairosWitness = .ok kc)
    (chronos : Chronos.verify H chronosStore now pc.rootDigest chronosWitness = .error e) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .error (.chronos e) := by
  rw [check_eq preflight, kairos, chronos]

theorem check_preflight_error {e : Preflight.Error}
    (preflight : Preflight.check digest fs root pin = .error e) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .error (.preflight e) := by
  simp [check, preflight, Except.mapError, bind, Except.bind]

/-- The preflight and Kairos verdicts, which read neither the clock nor the Chronos inputs. -/
theorem timelessRefusal_check :
    timelessRefusal (check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness) =
      match Preflight.check digest fs root pin with
      | .error e => some (.preflight e)
      | .ok pc => (refusal (Kairos.verify H kairosStore pc.rootDigest kairosWitness)).map .kairos := by
  cases hp : Preflight.check digest fs root pin with
  | error e => rw [check_preflight_error hp]; rfl
  | ok pc =>
    simp only
    cases hk : Kairos.verify H kairosStore pc.rootDigest kairosWitness with
    | error e => rw [check_kairos_error hp hk]; rfl
    | ok kc =>
      cases hc : Chronos.verify H chronosStore now pc.rootDigest chronosWitness with
      | error e => rw [check_chronos_error hp hk hc]; rfl
      | ok cc => rw [check_of hp hk hc]; rfl

theorem chronos_churn_preserves_kairos (chronosStore' : Chronos.TrustStore) (now' : Nat)
    (chronosWitness' : Chronos.Witness) :
    timelessRefusal (check digest fs root pin H kairosStore kairosWitness chronosStore' now'
        chronosWitness') =
      timelessRefusal (check digest fs root pin H kairosStore kairosWitness chronosStore now
        chronosWitness) := by
  rw [timelessRefusal_check, timelessRefusal_check]

theorem only_chronos_refuses {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (chronosStore' : Chronos.TrustStore) (now' : Nat)
    (chronosWitness' : Chronos.Witness) :
    (∃ cert', check digest fs root pin H kairosStore kairosWitness chronosStore' now'
        chronosWitness' = .ok cert') ∨
      ∃ e, check digest fs root pin H kairosStore kairosWitness chronosStore' now' chronosWitness' =
        .error (.chronos e) := by
  have same : timelessRefusal (check digest fs root pin H kairosStore kairosWitness chronosStore'
      now' chronosWitness') = timelessRefusal (check digest fs root pin H kairosStore kairosWitness
      chronosStore now chronosWitness) := by
    rw [timelessRefusal_check, timelessRefusal_check]
  rw [accepted] at same
  revert same
  cases check digest fs root pin H kairosStore kairosWitness chronosStore' now' chronosWitness' with
  | ok cert' => exact fun _ => .inl ⟨cert', rfl⟩
  | error e =>
    cases e with
    | chronos e => exact fun _ => .inr ⟨e, rfl⟩
    | preflight e => simp [timelessRefusal]
    | kairos e => simp [timelessRefusal]

/-! ## The root digest -/

theorem rootDigest_read (pc : Preflight.PreflightCert digest fs root pin) :
    ∃ bytes, Fs.lookup fs root = some bytes ∧ digest bytes = pc.rootDigest := by
  have path : (pc.row pc.root).file.path = root := pc.valid.2.1
  have present := (pc.row pc.root).file.present
  rw [path] at present
  exact ⟨_, present, (pc.row pc.root).file.hashed⟩

theorem rootDigest_of_pin {pinned : Digest} (pc : Preflight.PreflightCert digest fs root (some pinned)) :
    pc.rootDigest = pinned := by
  rcases pc.valid.2.2.2.1 with h | h
  · cases h
  · exact (Option.some.inj h).symm

/-! ## End-to-end -/

theorem check_preflight_sound {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (bases : cert.preflight.Index → Word) (layout : Preflight.SpanLayout cert.preflight bases) :
    Preflight.check digest fs root pin = .ok cert.preflight ∧ (cert.preflight.toClosure bases).Valid ∧
      SysLoader.PlanOrder .upstream (cert.preflight.toClosure bases) (cert.preflight.closureOrder bases) :=
  ⟨(check_ok accepted).1, Preflight.check_sound (check_ok accepted).1 bases layout,
    Preflight.bfs_order bases⟩

theorem check_sound_logs {cert : Cert digest fs root pin H kairosStore chronosStore}
    {kairosLog : List Kairos.Entry} {chronosLog : List Chronos.Entry}
    (kairosWellFormed : ∀ e ∈ kairosLog, e.Encodable)
    (kairosHonest : ∀ lm ∈ kairosStore.landmarks, lm.Matches H kairosLog)
    (chronosWellFormed : ∀ e ∈ chronosLog, e.Encodable)
    (chronosHonest : ∀ lm ∈ chronosStore.landmarks, lm.Matches H chronosLog)
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) :
    (∃ bytes, Fs.lookup fs root = some bytes ∧ digest bytes = cert.preflight.rootDigest) ∧
    ((kairosLog[kairosWitness.leafIndex]? = some kairosWitness.entry ∧
      kairosWitness.entry.rootSha256 = cert.preflight.rootDigest ∧
      kairosWitness.entry.checkerEpoch ∉ kairosStore.retiredEpochs ∧
      (∀ c, kairosStore.requiredClaim = some c → kairosWitness.entry.claimCid = c)) ∨
      Mtc.HashCollision H) ∧
    ((∃ lm, chronosStore.landmarks[chronosWitness.landmarkIdx]? = some lm ∧
      chronosLog[chronosWitness.leafIndex]? = some chronosWitness.entry ∧
      chronosWitness.entry.rootSha256 = cert.preflight.rootDigest ∧
      chronosStore.minimumIndex ≤ chronosWitness.leafIndex ∧
      (∀ range ∈ chronosStore.revoked, ¬ range.Contains chronosWitness.leafIndex) ∧
      chronosWitness.entry.notBefore ≤ now ∧ now < chronosWitness.entry.notAfter ∧
      lm.issuedAt ≤ now ∧ now - lm.issuedAt ≤ chronosStore.maxLandmarkAge ∧
      (∀ p, chronosStore.requiredPolicy = some p → chronosWitness.entry.policyId = p)) ∨
      Mtc.HashCollision H) := by
  obtain ⟨-, kairos, chronos⟩ := check_ok accepted
  exact ⟨rootDigest_read cert.preflight,
    Kairos.verify_sound_log kairosWellFormed kairosHonest kairos,
    Chronos.verify_sound_log chronosWellFormed chronosHonest chronos⟩

theorem clock_advance_preserves_kairos {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (now' : Nat) :
    Preflight.check digest fs root pin = .ok cert.preflight ∧
      Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos ∧
      ((∃ cert', check digest fs root pin H kairosStore kairosWitness chronosStore now'
          chronosWitness = .ok cert') ∨
        ∃ e, check digest fs root pin H kairosStore kairosWitness chronosStore now' chronosWitness =
          .error (.chronos e)) :=
  ⟨(check_ok accepted).1, (check_ok accepted).2.1,
    only_chronos_refuses accepted chronosStore now' chronosWitness⟩

theorem kairos_coalesce_preserves_admission {cert : Cert digest fs root pin H kairosStore chronosStore}
    {kairosStore' : Kairos.TrustStore} {innerIdx outerIdx : Nat} {outer : Kairos.Landmark}
    {coalesceProof : List Mtc.Digest}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (points : kairosWitness.landmarkIdx = innerIdx)
    (coalesced : kairosStore.coalesce H innerIdx outer coalesceProof = some (kairosStore', outerIdx)) :
    ∃ cert', check digest fs root pin H kairosStore' (kairosWitness.coalesce outerIdx coalesceProof)
      chronosStore now chronosWitness = .ok cert' := by
  obtain ⟨preflight, kairos, chronos⟩ := check_ok accepted
  obtain ⟨kc, kairos'⟩ := Kairos.coalesce_preserves_verify kairos points coalesced
  exact ⟨_, check_of preflight kairos' chronos⟩

theorem retired_kairos_epoch_rejects {pc : Preflight.PreflightCert digest fs root pin} {epoch : Nat}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (checked : kairosWitness.entry.checkerEpoch = epoch) :
    check digest fs root pin H (kairosStore.retire epoch) kairosWitness chronosStore now
      chronosWitness = .error (.kairos (.retiredEpoch epoch)) :=
  check_kairos_error preflight (Kairos.retireEpoch_rejects H kairosStore pc.rootDigest checked)

theorem retired_kairos_epoch_blocks_admission
    {cert : Cert digest fs root pin H kairosStore chronosStore} {epoch : Nat}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (checked : kairosWitness.entry.checkerEpoch = epoch) :
    check digest fs root pin H (kairosStore.retire epoch) kairosWitness chronosStore now
        chronosWitness = .error (.kairos (.retiredEpoch epoch)) ∧
      Preflight.check digest fs root pin = .ok cert.preflight ∧
      Chronos.verify H chronosStore now cert.preflight.rootDigest chronosWitness = .ok cert.chronos :=
  ⟨retired_kairos_epoch_rejects (check_ok accepted).1 checked, (check_ok accepted).1,
    (check_ok accepted).2.2⟩

theorem revoked_or_expired_chronos_blocks_admission
    {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) :
    (∀ range : Chronos.RevokedRange, range.Contains chronosWitness.leafIndex →
      check digest fs root pin H kairosStore kairosWitness (chronosStore.revoke range) now
        chronosWitness = .error (.chronos (.revoked chronosWitness.leafIndex))) ∧
    (∀ now', chronosWitness.entry.notAfter ≤ now' →
      check digest fs root pin H kairosStore kairosWitness chronosStore now' chronosWitness =
        .error (.chronos .expired)) ∧
    Preflight.check digest fs root pin = .ok cert.preflight ∧
    Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos := by
  obtain ⟨preflight, kairos, chronos⟩ := check_ok accepted
  refine ⟨fun range hit => ?_, fun now' late => ?_, preflight, kairos⟩
  · exact check_chronos_error preflight kairos (Chronos.revokeRange_rejects H chronosStore now _
      (Chronos.verify_facts chronos).1 hit)
  · exact check_chronos_error preflight kairos (Chronos.expired_rejects chronos late)

theorem pruned_chronos_blocks_admission {cert : Cert digest fs root pin H kairosStore chronosStore}
    {minimum : Nat}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (below : chronosWitness.leafIndex < minimum) :
    check digest fs root pin H kairosStore kairosWitness (chronosStore.prune minimum) now
        chronosWitness = .error (.chronos (.pruned chronosWitness.leafIndex minimum)) ∧
      Preflight.check digest fs root pin = .ok cert.preflight ∧
      Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos := by
  obtain ⟨preflight, kairos, -⟩ := check_ok accepted
  exact ⟨check_chronos_error preflight kairos (Chronos.prune_rejects H chronosStore now _ below),
    preflight, kairos⟩

theorem error_exit_code (error : Error) : error.exitCode = 126 ∨ error.exitCode = 127 := by
  rcases error with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [Error.exitCode]

theorem exitCode_preflight (error : Preflight.Error) :
    (Error.preflight error).exitCode = error.exitCode := by
  cases error <;> rfl

end Silmaril.Proofs.Elf.Link.Storeld.Admission
