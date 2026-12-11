module

public import Silmaril.Elf.Link.Storeld.Upstream.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Defs

/-! The decision of the `storeld-preflight` executable on one filesystem
snapshot. It rejects with the preflight error or dispatches upstream
`storeld-run` with `Upstream.wrapperArgs`. The executable reads the snapshot
from disk and spawns the loader. Both effects are outside this model.

With admission files, `dispatchAdmitted` decides instead: it dispatches only
when `Admission.check` admits the root in both the Kairos and the Chronos plane
at the given time. The executable reads the files and the clock; both are
inputs here. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Cli

open Silmaril.Process.LPS
open Silmaril.Formats
open SysLoader (DigestFn)

/-- What the executable reports and runs after an accepted check. -/
structure Accepted where
  /-- Each path and its digest, in upstream image-table order. The root is first. -/
  closure : List (Fs.Path × Digest)
  /-- The loader argv. Its first element is argv[0], which upstream CLI mode skips. -/
  argv : List Fs.Path

def Accepted.ofCert {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path}
    {pin : Option Digest} (cert : Preflight.PreflightCert digest fs root pin)
    (args : List Fs.Path) : Accepted :=
  ⟨cert.discovery.1.toList.map (fun file => (file.path, file.hash)),
    Upstream.wrapperArgs root args⟩

/-- Reject with the preflight error, or accept with the certificate's closure
and the upstream argv. -/
def dispatch (digest : DigestFn) (fs : Fs.FileSystem) (root : Fs.Path) (pin : Option Digest)
    (args : List Fs.Path) : Except Preflight.Error Accepted :=
  match Preflight.check digest fs root pin with
  | .error e => .error e
  | .ok cert => .ok (Accepted.ofCert cert args)

/-- The inputs of both admission planes: trust stores, witnesses and the time. -/
structure AdmissionInput where
  kairosStore : Admission.Kairos.TrustStore
  kairosWitness : Admission.Kairos.Witness
  chronosStore : Admission.Chronos.TrustStore
  now : Nat
  chronosWitness : Admission.Chronos.Witness

/-- `Admission.check` with the inputs. -/
abbrev AdmissionInput.check (input : AdmissionInput) (digest : DigestFn) (fs : Fs.FileSystem)
    (root : Fs.Path) (pin : Option Digest) (H : Mtc.HashFn) :=
  Admission.check digest fs root pin H input.kairosStore input.kairosWitness input.chronosStore
    input.now input.chronosWitness

/-- Reject with the first refusing plane, or accept with the preflight certificate's closure
and the upstream argv, as `dispatch` does. -/
def dispatchAdmitted (digest : DigestFn) (fs : Fs.FileSystem) (root : Fs.Path)
    (pin : Option Digest) (H : Mtc.HashFn) (input : AdmissionInput) (args : List Fs.Path) :
    Except Admission.Error Accepted :=
  match input.check digest fs root pin H with
  | .error e => .error e
  | .ok cert => .ok (Accepted.ofCert cert.preflight args)

/-- Build a snapshot from the files read, in reading order. -/
def snapshot (files : List (Fs.Path × List Byte)) : Fs.FileSystem :=
  files.foldl (fun fs file => Fs.set fs file.1 file.2) []

end Silmaril.Elf.Link.Storeld.Cli
