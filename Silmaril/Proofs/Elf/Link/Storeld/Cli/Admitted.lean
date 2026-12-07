module

public import Silmaril.Elf.Link.Storeld.Cli.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Cli

open Silmaril.Formats
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (SameMemoryAt)
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Cli
open SysLoader (DigestFn Placement State)

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
  {H : Mtc.HashFn} {input : AdmissionInput} {args : List Fs.Path}

theorem dispatchAdmitted_of_check_ok
    {cert : Admission.Cert digest fs root pin H input.kairosStore input.chronosStore}
    (accepted : input.check digest fs root pin H = .ok cert) :
    dispatchAdmitted digest fs root pin H input args = .ok (Accepted.ofCert cert.preflight args) := by
  unfold dispatchAdmitted
  rw [accepted]

theorem dispatchAdmitted_of_check_error {e : Admission.Error}
    (rejected : input.check digest fs root pin H = .error e) :
    dispatchAdmitted digest fs root pin H input args = .error e := by
  unfold dispatchAdmitted
  rw [rejected]

theorem dispatchAdmitted_error_iff {e : Admission.Error} :
    dispatchAdmitted digest fs root pin H input args = .error e ↔
      input.check digest fs root pin H = .error e := by
  constructor
  · intro h
    unfold dispatchAdmitted at h
    split at h <;> simp_all
  · exact dispatchAdmitted_of_check_error

theorem dispatchAdmitted_ok_cert {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    ∃ cert, input.check digest fs root pin H = .ok cert ∧ acc = Accepted.ofCert cert.preflight args := by
  unfold dispatchAdmitted at h
  split at h
  · cases h
  · rename_i cert accepted
    cases h
    exact ⟨cert, accepted, rfl⟩

theorem dispatchAdmitted_ok_dispatch {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    dispatch digest fs root pin args = .ok acc := by
  obtain ⟨cert, accepted, rfl⟩ := dispatchAdmitted_ok_cert h
  unfold Cli.dispatch
  rw [(Admission.check_ok accepted).1]

theorem dispatchAdmitted_ok_loaded {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc)
    {kairosLog : List Admission.Kairos.Entry} {chronosLog : List Admission.Chronos.Entry}
    (kairosWellFormed : ∀ e ∈ kairosLog, e.Encodable)
    (kairosHonest : ∀ lm ∈ input.kairosStore.landmarks, lm.Matches H kairosLog)
    (chronosWellFormed : ∀ e ∈ chronosLog, e.Encodable)
    (chronosHonest : ∀ lm ∈ input.chronosStore.landmarks, lm.Matches H chronosLog) :
    ∃ cert : Admission.Cert digest fs root pin H input.kairosStore input.chronosStore,
      input.check digest fs root pin H = .ok cert ∧
      acc = Accepted.ofCert cert.preflight args ∧
      acc.argv = Upstream.wrapperArgs root args ∧
      (∀ (bases : cert.preflight.Index → Word), Preflight.SpanLayout cert.preflight bases →
        (cert.preflight.toClosure bases).Valid ∧
        SysLoader.PlanOrder .upstream (cert.preflight.toClosure bases)
          (cert.preflight.closureOrder bases)) ∧
      (∀ {env : List Fs.Path} {s out : State} {keep : Nat → Prop} {entry : Word}
        (bases : cert.preflight.Index → Word) (_ : Preflight.SpanLayout cert.preflight bases)
        (place : (cert.preflight.toClosure bases).Index → Placement)
        (_ : SysLoader.PlanPlacement .upstream (cert.preflight.toClosure bases) place keep)
        (_ : s.model.fsys.image = fs) (core : Silmaril.X86.State)
        (_ : Upstream.Run digest env acc.argv (cert.preflight.toClosure bases)
          (cert.preflight.closureOrder bases) place s (.entered entry out)),
        entry = Upstream.entryAddress (cert.preflight.toClosure bases) ∧
        StoreldLoaded (cert.preflight.toClosure bases) ⟨core, out.mem⟩ ∧
        (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧ out.model.fsys.image = fs) ∧
      (∃ bytes, Fs.lookup fs root = some bytes ∧ digest bytes = cert.preflight.rootDigest) ∧
      ((kairosLog[input.kairosWitness.leafIndex]? = some input.kairosWitness.entry ∧
        input.kairosWitness.entry.rootSha256 = cert.preflight.rootDigest ∧
        input.kairosWitness.entry.checkerEpoch ∉ input.kairosStore.retiredEpochs ∧
        (∀ c, input.kairosStore.requiredClaim = some c → input.kairosWitness.entry.claimCid = c)) ∨
        Mtc.HashCollision H) ∧
      ((∃ lm, input.chronosStore.landmarks[input.chronosWitness.landmarkIdx]? = some lm ∧
        chronosLog[input.chronosWitness.leafIndex]? = some input.chronosWitness.entry ∧
        input.chronosWitness.entry.rootSha256 = cert.preflight.rootDigest ∧
        input.chronosStore.minimumIndex ≤ input.chronosWitness.leafIndex ∧
        (∀ range ∈ input.chronosStore.revoked, ¬ range.Contains input.chronosWitness.leafIndex) ∧
        input.chronosWitness.entry.notBefore ≤ input.now ∧
        input.now < input.chronosWitness.entry.notAfter ∧
        lm.issuedAt ≤ input.now ∧ input.now - lm.issuedAt ≤ input.chronosStore.maxLandmarkAge ∧
        (∀ p, input.chronosStore.requiredPolicy = some p → input.chronosWitness.entry.policyId = p)) ∨
        Mtc.HashCollision H) := by
  obtain ⟨cert, accepted, rfl⟩ := dispatchAdmitted_ok_cert h
  obtain ⟨read, kairos, chronos⟩ := Admission.check_sound_logs kairosWellFormed kairosHonest
    chronosWellFormed chronosHonest accepted
  refine ⟨cert, accepted, rfl, rfl, fun bases spans => ?_, ?_, read, kairos, chronos⟩
  · exact (Admission.check_preflight_sound accepted bases spans).2
  · intro env s out keep entry bases spans place placement image core run
    exact Admission.check_loaded_of_entered accepted bases spans place placement image core run

theorem dispatchAdmitted_coalesce_preserves {acc : Accepted}
    {kairosStore' : Admission.Kairos.TrustStore} {innerIdx outerIdx : Nat}
    {outer : Admission.Kairos.Landmark} {coalesceProof : List Mtc.Digest}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc)
    (points : input.kairosWitness.landmarkIdx = innerIdx)
    (coalesced : input.kairosStore.coalesce H innerIdx outer coalesceProof =
      some (kairosStore', outerIdx)) :
    dispatchAdmitted digest fs root pin H
      { input with kairosStore := kairosStore',
                   kairosWitness := input.kairosWitness.coalesce outerIdx coalesceProof } args =
      .ok acc := by
  obtain ⟨cert, accepted, rfl⟩ := dispatchAdmitted_ok_cert h
  obtain ⟨cert', accepted'⟩ :=
    Admission.kairos_coalesce_preserves_admission accepted points coalesced
  have same : cert'.preflight = cert.preflight := by
    have h1 := (Admission.check_ok accepted).1
    have h2 := (Admission.check_ok accepted').1
    rw [h1] at h2
    exact (Except.ok.inj h2).symm
  unfold dispatchAdmitted
  simp only [AdmissionInput.check] at accepted' ⊢
  rw [accepted']
  simp only [same]

theorem dispatchAdmitted_retired_kairos_rejects {pc : Preflight.PreflightCert digest fs root pin}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (retired : input.kairosWitness.entry.checkerEpoch ∈ input.kairosStore.retiredEpochs) :
    dispatchAdmitted digest fs root pin H input args =
      .error (.kairos (.retiredEpoch input.kairosWitness.entry.checkerEpoch)) := by
  apply dispatchAdmitted_of_check_error
  apply Admission.check_kairos_error preflight
  unfold Admission.Kairos.verify
  simp [retired]

theorem dispatchAdmitted_chronos_index_rejects {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    (∀ range : Admission.Chronos.RevokedRange, range.Contains input.chronosWitness.leafIndex →
      dispatchAdmitted digest fs root pin H
        { input with chronosStore := input.chronosStore.revoke range } args =
        .error (.chronos (.revoked input.chronosWitness.leafIndex))) ∧
    (∀ minimum, input.chronosWitness.leafIndex < minimum →
      dispatchAdmitted digest fs root pin H
        { input with chronosStore := input.chronosStore.prune minimum } args =
        .error (.chronos (.pruned input.chronosWitness.leafIndex minimum))) := by
  obtain ⟨cert, accepted, -⟩ := dispatchAdmitted_ok_cert h
  refine ⟨fun range hit => ?_, fun minimum below => ?_⟩
  · exact dispatchAdmitted_of_check_error
      ((Admission.revoked_or_expired_chronos_blocks_admission accepted).1 range hit)
  · exact dispatchAdmitted_of_check_error
      (Admission.pruned_chronos_blocks_admission accepted below).1

theorem dispatchAdmitted_clock {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    ∃ lm, input.chronosStore.landmarks[input.chronosWitness.landmarkIdx]? = some lm ∧
      ∀ now', dispatchAdmitted digest fs root pin H { input with now := now' } args =
        if now' < input.chronosWitness.entry.notBefore then .error (.chronos .notYetValid)
        else if input.chronosWitness.entry.notAfter ≤ now' then .error (.chronos .expired)
        else if now' < lm.issuedAt then .error (.chronos .futureLandmark)
        else if input.chronosStore.maxLandmarkAge < now' - lm.issuedAt then
          .error (.chronos .staleLandmark)
        else .ok acc := by
  obtain ⟨cert, accepted, rfl⟩ := dispatchAdmitted_ok_cert h
  obtain ⟨preflight, kairos, chronos⟩ := Admission.check_ok accepted
  obtain ⟨unpruned, unrevoked, found, valid, encodable, window, -, included, rootMatches,
    policyOk⟩ := Admission.Chronos.verify_facts chronos
  refine ⟨cert.chronos.landmark, found, fun now' => ?_⟩
  have reject := fun (e : Admission.Chronos.Error)
      (r : Admission.Chronos.verify H input.chronosStore now' cert.preflight.rootDigest
        input.chronosWitness = .error e) =>
    dispatchAdmitted_of_check_error (input := { input with now := now' }) (args := args)
      (Admission.check_chronos_error preflight kairos r)
  split_ifs with early late future stale
  · exact reject _ (Admission.Chronos.notYetValid_rejects chronos early)
  · exact reject _ (Admission.Chronos.expired_rejects chronos late)
  · exact reject _ (Admission.Chronos.futureLandmark_rejects chronos ⟨by omega, by omega⟩ future)
  · exact reject _ (Admission.Chronos.staleLandmark_rejects chronos ⟨by omega, by omega⟩
      (by omega) stale)
  · obtain ⟨cc, hcc⟩ := Admission.Chronos.verify_of (now := now') unpruned unrevoked found valid
      encodable ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ included rootMatches policyOk
    have := Admission.check_of (now := now') preflight kairos hcc
    unfold dispatchAdmitted
    simp only [AdmissionInput.check] at this ⊢
    rw [this]

theorem dispatchAdmitted_retire_rejects {acc : Accepted} {epoch : Nat}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc)
    (checked : input.kairosWitness.entry.checkerEpoch = epoch) :
    dispatchAdmitted digest fs root pin H
        { input with kairosStore := input.kairosStore.retire epoch } args =
      .error (.kairos (.retiredEpoch epoch)) := by
  obtain ⟨cert, accepted, -⟩ := dispatchAdmitted_ok_cert h
  subst checked
  exact dispatchAdmitted_retired_kairos_rejects (input := { input with
    kairosStore := input.kairosStore.retire input.kairosWitness.entry.checkerEpoch })
    (Admission.check_ok accepted).1 (List.mem_cons_self ..)

theorem dispatchAdmitted_expired_or_revoked_chronos_rejects {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    (∀ range : Admission.Chronos.RevokedRange, range.Contains input.chronosWitness.leafIndex →
      dispatchAdmitted digest fs root pin H
        { input with chronosStore := input.chronosStore.revoke range } args =
        .error (.chronos (.revoked input.chronosWitness.leafIndex))) ∧
    (∀ minimum, input.chronosWitness.leafIndex < minimum →
      dispatchAdmitted digest fs root pin H
        { input with chronosStore := input.chronosStore.prune minimum } args =
        .error (.chronos (.pruned input.chronosWitness.leafIndex minimum))) ∧
    (∀ now', input.chronosWitness.entry.notAfter ≤ now' →
      dispatchAdmitted digest fs root pin H { input with now := now' } args =
        .error (.chronos .expired)) ∧
    ∀ e : Admission.Chronos.Error, (Admission.Error.chronos e).exitCode = 126 := by
  obtain ⟨revoked, pruned⟩ := dispatchAdmitted_chronos_index_rejects h
  obtain ⟨lm, -, clock⟩ := dispatchAdmitted_clock h
  refine ⟨revoked, pruned, fun now' late => ?_, fun _ => rfl⟩
  rw [clock now']
  have : ¬ now' < input.chronosWitness.entry.notBefore := by
    obtain ⟨cert, accepted, -⟩ := dispatchAdmitted_ok_cert h
    have := (Admission.Chronos.verify_facts (Admission.check_ok accepted).2.2).2.2.2.2.2.1
    omega
  simp [this, late]

theorem dispatchAdmitted_exitCode {e : Admission.Error} :
    e.exitCode = 126 ∨ (e.exitCode = 127 ∧ ∃ p, e = .preflight (.notFound p)) := by
  rcases e with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [Admission.Error.exitCode]

end Silmaril.Proofs.Elf.Link.Storeld.Cli
