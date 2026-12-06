module

public import Silmaril.Elf.Link.Storeld.Upstream.Defs

/-! The decision of the `storeld-preflight` executable on one filesystem
snapshot. It rejects with the preflight error or dispatches upstream
`storeld-run` with `Upstream.wrapperArgs`. The executable reads the snapshot
from disk and spawns the loader. Both effects are outside this model. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Cli

open Silmaril.Process.LPS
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

/-- Build a snapshot from the files read, in reading order. -/
def snapshot (files : List (Fs.Path × List Byte)) : Fs.FileSystem :=
  files.foldl (fun fs file => Fs.set fs file.1 file.2) []

end Silmaril.Elf.Link.Storeld.Cli
