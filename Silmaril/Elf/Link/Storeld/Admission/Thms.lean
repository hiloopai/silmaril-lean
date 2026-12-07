module

public import Silmaril.Elf.Link.Storeld.Admission.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Kairos.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Chronos.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Wire.Thms
public import Silmaril.Elf.Link.Storeld.Preflight.Thms
public import Silmaril.Elf.Link.Storeld.Upstream.Thms
public import Silmaril.Elf.Link.Storeld.SysLoader.Sha256
import Silmaril.Proofs.Elf.Link.Storeld.Admission.Compose

/-!
# STORELD admission: theorems

* Domain separation: a Kairos leaf is never a Chronos leaf (`kairos_ne_chronos_bytes`), and
  neither decoder accepts the other plane's leaves.
* End to end: an admitted closure is the one `Preflight.check` accepts, so it is a valid closure
  at every page-aligned disjoint layout and an upstream run that enters it has loaded it
  (`check_preflight_sound`, `check_loaded_of_entered`); and both logs contain entries for the
  digest of the root image read from the snapshot (`check_sound_logs`).
* Orthogonality: the clock and every Chronos input change only the Chronos verdict
  (`timelessRefusal_check`, `chronos_churn_preserves_kairos`, `clock_advance_preserves_kairos`).
* Kairos maintenance: coalescing keeps admission (`kairos_coalesce_preserves_admission`) and
  retiring an epoch blocks it (`retired_kairos_epoch_blocks_admission`).
* Chronos maintenance: revocation, expiry and pruning block admission while the preflight and
  Kairos verdicts stand (`revoked_or_expired_chronos_blocks_admission`,
  `pruned_chronos_blocks_admission`).
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission

open Silmaril.Formats
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (SameMemoryAt)
open SysLoader (DigestFn Placement State)

/-! ## Wire format -/

theorem kairos_ne_chronos_bytes (k : Kairos.Entry) (c : Chronos.Entry) : k.encode ≠ c.encode :=
  Proofs.Elf.Link.Storeld.Admission.kairos_ne_chronos_bytes k c

theorem chronos_decode_kairos (k : Kairos.Entry) : Chronos.Entry.decode k.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.chronos_decode_kairos k

theorem kairos_decode_chronos (c : Chronos.Entry) : Kairos.Entry.decode c.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.kairos_decode_chronos c

theorem error_exit_code (error : Error) : error.exitCode = 126 ∨ error.exitCode = 127 :=
  Proofs.Elf.Link.Storeld.Admission.error_exit_code error

/-- Preflight refusals keep the exit code of `storeld-preflight`. -/
theorem exitCode_preflight (error : Preflight.Error) :
    (Error.preflight error).exitCode = error.exitCode :=
  Proofs.Elf.Link.Storeld.Admission.exitCode_preflight error

/-- STORELD's SHA-256 probe digest is `Mtc.sha256Hash`, read as a little-endian number. -/
theorem sha256_eq_sha256Hash (bytes : List Byte) :
    SysLoader.sha256 bytes = (Mtc.sha256Hash (bytes.map UInt8.ofBitVec)).toBitVecLE :=
  Proofs.Elf.Link.Storeld.Admission.sha256_eq_sha256Hash bytes

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
  {H : Mtc.HashFn} {kairosStore : Kairos.TrustStore} {kairosWitness : Kairos.Witness}
  {chronosStore : Chronos.TrustStore} {now : Nat} {chronosWitness : Chronos.Witness}

/-! ## The composition -/

theorem check_ok {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) :
    Preflight.check digest fs root pin = .ok cert.preflight ∧
      Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos ∧
      Chronos.verify H chronosStore now cert.preflight.rootDigest chronosWitness = .ok cert.chronos :=
  Proofs.Elf.Link.Storeld.Admission.check_ok accepted

theorem check_of {pc : Preflight.PreflightCert digest fs root pin}
    {kc : Kairos.Cert H kairosStore pc.rootDigest} {cc : Chronos.Cert H chronosStore pc.rootDigest}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (kairos : Kairos.verify H kairosStore pc.rootDigest kairosWitness = .ok kc)
    (chronos : Chronos.verify H chronosStore now pc.rootDigest chronosWitness = .ok cc) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok ⟨pc, kc, cc⟩ :=
  Proofs.Elf.Link.Storeld.Admission.check_of preflight kairos chronos

theorem check_preflight_error {e : Preflight.Error}
    (preflight : Preflight.check digest fs root pin = .error e) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .error (.preflight e) :=
  Proofs.Elf.Link.Storeld.Admission.check_preflight_error preflight

theorem check_kairos_error {pc : Preflight.PreflightCert digest fs root pin} {e : Kairos.Error}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (kairos : Kairos.verify H kairosStore pc.rootDigest kairosWitness = .error e) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .error (.kairos e) :=
  Proofs.Elf.Link.Storeld.Admission.check_kairos_error preflight kairos

theorem check_chronos_error {pc : Preflight.PreflightCert digest fs root pin}
    {kc : Kairos.Cert H kairosStore pc.rootDigest} {e : Chronos.Error}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (kairos : Kairos.verify H kairosStore pc.rootDigest kairosWitness = .ok kc)
    (chronos : Chronos.verify H chronosStore now pc.rootDigest chronosWitness = .error e) :
    check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .error (.chronos e) :=
  Proofs.Elf.Link.Storeld.Admission.check_chronos_error preflight kairos chronos

/-! ## The root digest -/

/-- The admitted digest is the digest of the root file's bytes in the snapshot. -/
theorem rootDigest_read (pc : Preflight.PreflightCert digest fs root pin) :
    ∃ bytes, Fs.lookup fs root = some bytes ∧ digest bytes = pc.rootDigest :=
  Proofs.Elf.Link.Storeld.Admission.rootDigest_read pc

theorem rootDigest_of_pin {pinned : Digest} (pc : Preflight.PreflightCert digest fs root (some pinned)) :
    pc.rootDigest = pinned :=
  Proofs.Elf.Link.Storeld.Admission.rootDigest_of_pin pc

/-! ## End to end -/

/-- An admitted closure is a valid STORELD closure at every page-aligned, disjoint layout, in
upstream load order. -/
theorem check_preflight_sound {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (bases : cert.preflight.Index → Word) (layout : Preflight.SpanLayout cert.preflight bases) :
    Preflight.check digest fs root pin = .ok cert.preflight ∧ (cert.preflight.toClosure bases).Valid ∧
      SysLoader.PlanOrder .upstream (cert.preflight.toClosure bases) (cert.preflight.closureOrder bases) :=
  Proofs.Elf.Link.Storeld.Admission.check_preflight_sound accepted bases layout

/-- An upstream loader run that enters an admitted closure has loaded it (`StoreldLoaded`). -/
theorem check_loaded_of_entered {cert : Cert digest fs root pin H kairosStore chronosStore}
    {env argv : List Fs.Path} {s out : State} {keep : Nat → Prop} {entry : Word}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert)
    (bases : cert.preflight.Index → Word) (spans : Preflight.SpanLayout cert.preflight bases)
    (place : (cert.preflight.toClosure bases).Index → Placement)
    (placement : SysLoader.PlanPlacement .upstream (cert.preflight.toClosure bases) place keep)
    (image : s.model.fsys.image = fs) (core : Silmaril.X86.State)
    (run : Upstream.Run digest env argv (cert.preflight.toClosure bases)
      (cert.preflight.closureOrder bases) place s (.entered entry out)) :
    entry = Upstream.entryAddress (cert.preflight.toClosure bases) ∧
    StoreldLoaded (cert.preflight.toClosure bases) ⟨core, out.mem⟩ ∧
    (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧ out.model.fsys.image = fs :=
  Wrapper.loaded_of_entered (check_ok accepted).1 bases spans place placement image core run

/-- Against landmarks pinning subtrees of the two logs, admission puts the digest of the root
image read from the snapshot in both: in the proof log under a live epoch, and in the
operational log unpruned, unrevoked, valid now and under a fresh landmark, unless `H` has a
collision. -/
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
      Mtc.HashCollision H) :=
  Proofs.Elf.Link.Storeld.Admission.check_sound_logs kairosWellFormed kairosHonest
    chronosWellFormed chronosHonest accepted

/-! ## Orthogonality

`Kairos.verify` takes no time and no Chronos input, by its signature. The theorems below
say the same of the composed check. -/

/-- The preflight and Kairos verdicts of `check` read neither the clock nor any Chronos input. -/
theorem timelessRefusal_check :
    timelessRefusal (check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness) =
      match Preflight.check digest fs root pin with
      | .error e => some (.preflight e)
      | .ok pc => (refusal (Kairos.verify H kairosStore pc.rootDigest kairosWitness)).map .kairos :=
  Proofs.Elf.Link.Storeld.Admission.timelessRefusal_check

/-- Any change of the Chronos store (pruning, revoking ranges, rotating landmarks), of the
Chronos witness, or of the clock leaves the preflight and Kairos verdicts as they were. -/
theorem chronos_churn_preserves_kairos (chronosStore' : Chronos.TrustStore) (now' : Nat)
    (chronosWitness' : Chronos.Witness) :
    timelessRefusal (check digest fs root pin H kairosStore kairosWitness chronosStore' now'
        chronosWitness') =
      timelessRefusal (check digest fs root pin H kairosStore kairosWitness chronosStore now
        chronosWitness) :=
  Proofs.Elf.Link.Storeld.Admission.chronos_churn_preserves_kairos chronosStore' now'
    chronosWitness'

/-- After an admission, only the Chronos plane can refuse under other Chronos inputs. -/
theorem only_chronos_refuses {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (chronosStore' : Chronos.TrustStore) (now' : Nat)
    (chronosWitness' : Chronos.Witness) :
    (∃ cert', check digest fs root pin H kairosStore kairosWitness chronosStore' now'
        chronosWitness' = .ok cert') ∨
      ∃ e, check digest fs root pin H kairosStore kairosWitness chronosStore' now' chronosWitness' =
        .error (.chronos e) :=
  Proofs.Elf.Link.Storeld.Admission.only_chronos_refuses accepted chronosStore' now' chronosWitness'

/-- Moving the clock keeps the preflight and Kairos certificates of an admission; at the new
time the check accepts or refuses in the Chronos plane, for instance once the entry expired. -/
theorem clock_advance_preserves_kairos {cert : Cert digest fs root pin H kairosStore chronosStore}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (now' : Nat) :
    Preflight.check digest fs root pin = .ok cert.preflight ∧
      Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos ∧
      ((∃ cert', check digest fs root pin H kairosStore kairosWitness chronosStore now'
          chronosWitness = .ok cert') ∨
        ∃ e, check digest fs root pin H kairosStore kairosWitness chronosStore now' chronosWitness =
          .error (.chronos e)) :=
  Proofs.Elf.Link.Storeld.Admission.clock_advance_preserves_kairos accepted now'

/-! ## Maintenance -/

/-- Coalescing the Kairos landmark of an admission keeps it admitted, with the witness moved to
the coalesced landmark and nothing else changed. -/
theorem kairos_coalesce_preserves_admission {cert : Cert digest fs root pin H kairosStore chronosStore}
    {kairosStore' : Kairos.TrustStore} {innerIdx outerIdx : Nat} {outer : Kairos.Landmark}
    {coalesceProof : List Mtc.Digest}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (points : kairosWitness.landmarkIdx = innerIdx)
    (coalesced : kairosStore.coalesce H innerIdx outer coalesceProof = some (kairosStore', outerIdx)) :
    ∃ cert', check digest fs root pin H kairosStore' (kairosWitness.coalesce outerIdx coalesceProof)
      chronosStore now chronosWitness = .ok cert' :=
  Proofs.Elf.Link.Storeld.Admission.kairos_coalesce_preserves_admission accepted points coalesced

/-- Once the preflight passes, retiring the witness's checker epoch refuses in the Kairos
plane, whatever the Chronos inputs. -/
theorem retired_kairos_epoch_rejects {pc : Preflight.PreflightCert digest fs root pin} {epoch : Nat}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (checked : kairosWitness.entry.checkerEpoch = epoch) :
    check digest fs root pin H (kairosStore.retire epoch) kairosWitness chronosStore now
      chronosWitness = .error (.kairos (.retiredEpoch epoch)) :=
  Proofs.Elf.Link.Storeld.Admission.retired_kairos_epoch_rejects preflight checked

theorem retired_kairos_epoch_blocks_admission
    {cert : Cert digest fs root pin H kairosStore chronosStore} {epoch : Nat}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (checked : kairosWitness.entry.checkerEpoch = epoch) :
    check digest fs root pin H (kairosStore.retire epoch) kairosWitness chronosStore now
        chronosWitness = .error (.kairos (.retiredEpoch epoch)) ∧
      Preflight.check digest fs root pin = .ok cert.preflight ∧
      Chronos.verify H chronosStore now cert.preflight.rootDigest chronosWitness = .ok cert.chronos :=
  Proofs.Elf.Link.Storeld.Admission.retired_kairos_epoch_blocks_admission accepted checked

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
    Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos :=
  Proofs.Elf.Link.Storeld.Admission.revoked_or_expired_chronos_blocks_admission accepted

theorem pruned_chronos_blocks_admission {cert : Cert digest fs root pin H kairosStore chronosStore}
    {minimum : Nat}
    (accepted : check digest fs root pin H kairosStore kairosWitness chronosStore now chronosWitness =
      .ok cert) (below : chronosWitness.leafIndex < minimum) :
    check digest fs root pin H kairosStore kairosWitness (chronosStore.prune minimum) now
        chronosWitness = .error (.chronos (.pruned chronosWitness.leafIndex minimum)) ∧
      Preflight.check digest fs root pin = .ok cert.preflight ∧
      Kairos.verify H kairosStore cert.preflight.rootDigest kairosWitness = .ok cert.kairos :=
  Proofs.Elf.Link.Storeld.Admission.pruned_chronos_blocks_admission accepted below

end Silmaril.Elf.Link.Storeld.Admission
