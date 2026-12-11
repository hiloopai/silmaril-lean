module

public import Silmaril.Elf.Link.Storeld.Preflight.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Preflight.Sound

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Preflight

open Silmaril.Process.LPS
open SysLoader (DigestFn FilesPresent PlanOrder)

variable {digest : DigestFn} {fs : Fs.FileSystem} {rootPath : Fs.Path} {expectedRoot : Option Digest}
variable {cert : PreflightCert digest fs rootPath expectedRoot}

theorem File.checked (file : File digest fs) : checkStoreldWf file.blob = true := by
  have valid : file.image.Valid file.blob := file.valid
  simp [checkStoreldWf, show parse file.blob = some file.image from file.parsed, valid]

/-- Every certificate returned by the checker instantiates a valid closure at
any non-overlapping, page-aligned assignment of runtime addresses. -/
theorem check_sound (_accepted : check digest fs rootPath expectedRoot = .ok cert)
    (bases : cert.Index → Word) (layout : SpanLayout cert bases) :
    (cert.toClosure bases).Valid :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.check_sound bases layout

theorem files_present (bases : cert.Index → Word) {model : Model} (image : model.fsys.image = fs) :
    FilesPresent (cert.toClosure bases) model :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.files_present bases image

theorem bfs_order (bases : cert.Index → Word) :
    PlanOrder .upstream (cert.toClosure bases) (cert.closureOrder bases) :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.bfs_order bases

theorem hashes_authenticated :
    (∀ i s r, (cert.row i).file.image.refs[s]? = some r →
      ∃ j, cert.toLayout.resolve i s = some j ∧
        ∃ bytes, Fs.lookup fs r.path = some bytes ∧ digest bytes = r.hash) ∧
    ∀ h, expectedRoot = some h → ∃ bytes, Fs.lookup fs rootPath = some bytes ∧ digest bytes = h :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.hashes_authenticated

theorem entry_mapped :
    let im := (cert.row cert.root).file.image
    im.header.entry ≠ 0 ∧ im.mapped 5 im.entryOffset 1 :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.entry_mapped

theorem error_exit_code (error : Error) : error.exitCode = 126 ∨ error.exitCode = 127 := by
  cases error <;> simp [Error.exitCode]

end Silmaril.Elf.Link.Storeld.Preflight
