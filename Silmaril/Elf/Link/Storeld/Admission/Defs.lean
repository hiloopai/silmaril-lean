module

public import Silmaril.Elf.Link.Storeld.Preflight.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Kairos.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Chronos.Defs

/-!
# STORELD admission: preflight, then Kairos, then Chronos

`check` admits a STORELD closure for loading when three independent checks pass on the same
root digest, the digest of the root image actually read from the filesystem snapshot:

1. `Preflight.check` validates the closure on the immutable filesystem;
2. `Kairos.verify` finds the root in the timeless proof log, under a non-retired checker epoch;
3. `Chronos.verify` finds the root in the operational log, cleared at `now`.

The planes share no state: Kairos reads no clock and no Chronos store, so time passing and
Chronos pruning, revocation and rotation change only the Chronos verdict
(`Admission.clock_advance_preserves_kairos`, `Admission.chronos_churn_preserves_kairos`).
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission

open Silmaril.Formats
open Silmaril.Process.LPS
open SysLoader (DigestFn)

inductive Error where
  | preflight (e : Preflight.Error)
  | kairos (e : Kairos.Error)
  | chronos (e : Chronos.Error)
  deriving DecidableEq, Repr

/-- 127 for a missing file, as the loader reports it; 126 for every other refusal. -/
def Error.exitCode : Error → Nat
  | .preflight (.notFound _) => 127
  | _ => 126

/-- The digest of the root image the preflight read from the snapshot. -/
def _root_.Silmaril.Elf.Link.Storeld.Preflight.PreflightCert.rootDigest {digest : DigestFn}
    {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
    (cert : Preflight.PreflightCert digest fs root pin) : Digest :=
  (cert.row cert.root).file.hash

/-- Both planes admit the digest of the checked root image: the certificate types say so. -/
structure Cert (digest : DigestFn) (fs : Fs.FileSystem) (root : Fs.Path) (pin : Option Digest)
    (H : Mtc.HashFn) (kairosStore : Kairos.TrustStore) (chronosStore : Chronos.TrustStore) where
  preflight : Preflight.PreflightCert digest fs root pin
  kairos : Kairos.Cert H kairosStore preflight.rootDigest
  chronos : Chronos.Cert H chronosStore preflight.rootDigest

def check (digest : DigestFn) (fs : Fs.FileSystem) (root : Fs.Path) (pin : Option Digest)
    (H : Mtc.HashFn) (kairosStore : Kairos.TrustStore) (kairosWitness : Kairos.Witness)
    (chronosStore : Chronos.TrustStore) (now : Nat) (chronosWitness : Chronos.Witness) :
    Except Error (Cert digest fs root pin H kairosStore chronosStore) := do
  let preflight ← (Preflight.check digest fs root pin).mapError .preflight
  let kairos ← (Kairos.verify H kairosStore preflight.rootDigest kairosWitness).mapError .kairos
  let chronos ←
    (Chronos.verify H chronosStore now preflight.rootDigest chronosWitness).mapError .chronos
  return ⟨preflight, kairos, chronos⟩

/-- Why the preflight or Kairos plane refused; Chronos refusals and acceptance both read
`none`. -/
def timelessRefusal {α : Type} : Except Error α → Option Error
  | .error (.chronos _) => none
  | .error e => some e
  | .ok _ => none

end Silmaril.Elf.Link.Storeld.Admission
