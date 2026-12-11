module

public import Silmaril.Elf.Link.Storeld.Cli.Defs
public import Silmaril.Elf.Link.Storeld.Preflight.Thms
public import Silmaril.Elf.Link.Storeld.Upstream.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Codec.Thms
import Silmaril.Proofs.Elf.Link.Storeld.Cli.Admitted

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Cli

open Silmaril.Formats
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (SameMemoryAt)
open SysLoader (DigestFn Placement State)

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
    {args : List Fs.Path}

/-- A rejection is the modeled wrapper outcome, before any loader runs. -/
theorem dispatch_error {e : Preflight.Error} (h : dispatch digest fs root pin args = .error e)
    (env : List Fs.Path) (s : State) (keep : Nat → Prop) :
    Wrapper.Run digest fs root pin env args s keep (.exited e.exitCode) := by
  unfold dispatch at h
  split at h <;> cases h
  exact .rejected (by assumption)

theorem dispatch_error_code {e : Preflight.Error}
    (_h : dispatch digest fs root pin args = .error e) :
    e.exitCode = 126 ∨ e.exitCode = 127 :=
  Preflight.error_exit_code e

/-- Dispatch happens only with a preflight certificate. The reported closure
is the certificate's discovery table. Upstream parses the argv as a verified
run of exactly this root and these arguments. -/
theorem dispatch_ok {acc : Accepted} (h : dispatch digest fs root pin args = .ok acc)
    (env : List Fs.Path) :
    (∃ cert, Preflight.check digest fs root pin = .ok cert ∧
      acc = Accepted.ofCert cert args) ∧
      acc.argv = Upstream.wrapperArgs root args ∧
      Upstream.parseCli env acc.argv =
        some ⟨⟨true, env.contains (DynElf.nm "STORELD_STATS=1")⟩, root, args⟩ := by
  unfold dispatch at h
  split at h <;> cases h
  exact ⟨⟨_, by assumption, rfl⟩, rfl, Upstream.wrapper_cli env root args⟩

/-! ## Admitted dispatch

`dispatchAdmitted` runs `Admission.check`, so it dispatches exactly what `dispatch` would, and
only when both admission planes admit the root image read from the snapshot. -/

variable {H : Mtc.HashFn} {input : AdmissionInput}

theorem dispatchAdmitted_error_iff {e : Admission.Error} :
    dispatchAdmitted digest fs root pin H input args = .error e ↔
      input.check digest fs root pin H = .error e :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_error_iff

theorem dispatchAdmitted_ok_cert {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    ∃ cert, input.check digest fs root pin H = .ok cert ∧ acc = Accepted.ofCert cert.preflight args :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_ok_cert h

/-- Admission only narrows `dispatch`: an admitted dispatch is the unadmitted one, with the same
closure and argv. -/
theorem dispatchAdmitted_ok_dispatch {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    dispatch digest fs root pin args = .ok acc :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_ok_dispatch h

/-- An admitted dispatch runs upstream as `dispatch` does: a valid closure in upstream plan
order at every page-aligned disjoint layout, the argv `Upstream.wrapperArgs root args`, and an
upstream run of that argv that enters the closure has loaded it (`StoreldLoaded`). Against
landmarks pinning subtrees of the two logs, both logs contain the digest of the root image read
from the snapshot, unless `H` has a collision. -/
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
        Mtc.HashCollision H) :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_ok_loaded h kairosWellFormed kairosHonest
    chronosWellFormed chronosHonest

/-- Every refusal exits 126, except a missing closure file, which exits 127 as the loader
reports it. No refusal starts the loader. -/
theorem dispatchAdmitted_exitCode {e : Admission.Error}
    (_rejected : dispatchAdmitted digest fs root pin H input args = .error e) :
    e.exitCode = 126 ∨ (e.exitCode = 127 ∧ ∃ p, e = .preflight (.notFound p)) :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_exitCode

/-- Coalescing the Kairos landmark of an admitted dispatch keeps the same dispatch, with the
witness moved to the coalesced landmark. -/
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
      .ok acc :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_coalesce_preserves h points coalesced

/-- Once the preflight passes, a witness checked in a retired epoch is refused in the Kairos
plane with exit code 126, whatever the Chronos inputs and the clock. -/
theorem dispatchAdmitted_retired_kairos_rejects {pc : Preflight.PreflightCert digest fs root pin}
    (preflight : Preflight.check digest fs root pin = .ok pc)
    (retired : input.kairosWitness.entry.checkerEpoch ∈ input.kairosStore.retiredEpochs) :
    dispatchAdmitted digest fs root pin H input args =
        .error (.kairos (.retiredEpoch input.kairosWitness.entry.checkerEpoch)) ∧
      (Admission.Error.kairos (.retiredEpoch input.kairosWitness.entry.checkerEpoch)).exitCode =
        126 :=
  ⟨Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_retired_kairos_rejects preflight retired, rfl⟩

/-- Retiring the epoch of an admitted dispatch's Kairos witness refuses it. -/
theorem dispatchAdmitted_retire_rejects {acc : Accepted} {epoch : Nat}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc)
    (checked : input.kairosWitness.entry.checkerEpoch = epoch) :
    dispatchAdmitted digest fs root pin H
        { input with kairosStore := input.kairosStore.retire epoch } args =
      .error (.kairos (.retiredEpoch epoch)) :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_retire_rejects h checked

/-- After an admitted dispatch, revoking a range containing the Chronos leaf index, pruning
above it, or moving the clock to or past `notAfter` refuses in the Chronos plane, with exit
code 126. -/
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
    ∀ e : Admission.Chronos.Error, (Admission.Error.chronos e).exitCode = 126 :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_expired_or_revoked_chronos_rejects h

/-- The clock alone decides an admitted dispatch at another time: before `notBefore`, at or
after `notAfter`, before the landmark was issued, or more than `maxLandmarkAge` after it the
Chronos plane refuses; otherwise the same dispatch happens. -/
theorem dispatchAdmitted_clock {acc : Accepted}
    (h : dispatchAdmitted digest fs root pin H input args = .ok acc) :
    ∃ lm, input.chronosStore.landmarks[input.chronosWitness.landmarkIdx]? = some lm ∧
      ∀ now', dispatchAdmitted digest fs root pin H { input with now := now' } args =
        if now' < input.chronosWitness.entry.notBefore then .error (.chronos .notYetValid)
        else if input.chronosWitness.entry.notAfter ≤ now' then .error (.chronos .expired)
        else if now' < lm.issuedAt then .error (.chronos .futureLandmark)
        else if input.chronosStore.maxLandmarkAge < now' - lm.issuedAt then
          .error (.chronos .staleLandmark)
        else .ok acc :=
  Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_clock h

end Silmaril.Elf.Link.Storeld.Cli
