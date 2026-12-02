module
public import Silmaril.Formats.Sqlite.Integrity.FileHeader.Defs
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs
public import Silmaril.Formats.Sqlite.File.Verdict.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.FileHeader

/-! # The two header readers agree

* On a file `File.parseHeader?` accepts, Integrity's `HeaderAt` holds for some
  raw header (`exists_headerAt_of_parseHeader?`), and every raw header it
  holds for agrees with the parsed one (`Header.Agrees.of_parseHeader?`). A
  database realizing a file that `File.parse?` admits therefore has the parsed
  header's fields (`Realizes.agrees`). If it is physically supported, it also
  has the admitted image's page count (`Realizes.pageCount_eq`).
* A file realizing a physically supported database with valid geometry meets
  no invalid condition of `File.verdict`
  (`invalid_check_eq_false_of_supported`). The only unsupported conditions it
  can meet are nonzero bytes 72–91, a partial last page and the page limit
  (`unsupported_check_of_supported`). Integrity reads none of these.
* So a file whose realizing database passes either Integrity profile is never
  `invalid` in `File.verdict` (`verdict_ne_invalid_of_check_pass`). Under the
  `exact` trailing policy, with zero bytes 72–91, `File.parse?` admits it with
  the same page count (`parse?_of_check_pass_exact`).
-/

public section
namespace Silmaril.Formats.Sqlite.Integrity

theorem Header.Agrees.usableSize {raw : Header} {header : File.Header} (h : raw.Agrees header) :
    raw.usableSize = header.usableSize := by
  simp [Header.usableSize, File.Header.usableSize, h.pageSize, h.reserved]

theorem exists_headerAt_of_parseHeader? {s : Bytes} {header : File.Header}
    (h : File.parseHeader? s = some header) : ∃ raw, HeaderAt s raw ∧ raw.Agrees header :=
  have hr := Proofs.Formats.Sqlite.Integrity.FileHeader.parseHeader?_headerAt h
  ⟨_, hr, Proofs.Formats.Sqlite.Integrity.FileHeader.parseHeader?_agrees h hr⟩

theorem Header.Agrees.of_parseHeader? {s : Bytes} {header : File.Header} {raw : Header}
    (h : File.parseHeader? s = some header) (hr : HeaderAt s raw) : raw.Agrees header :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.parseHeader?_agrees h hr

theorem Realizes.agrees {s : Bytes} {db : Database} {image : File.Image} (hr : Realizes s db)
    (hp : File.parse? s = some image) : db.header.Agrees image.header :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.realizes_agrees hr hp

theorem Realizes.pageCount_eq {s : Bytes} {db : Database} {image : File.Image}
    (hr : Realizes s db) (hs : PhysicalSupported db) (hp : File.parse? s = some image) :
    image.pageCount = db.pages.length :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.pageCount_eq hr hs hp

theorem invalid_check_eq_false_of_supported {s : Bytes} {db : Database}
    (hr : HeaderAt s db.header) (hs : PhysicalSupported db)
    (hg : db.header.GeometryValid s.length) (r : File.Invalid) :
    File.Invalid.check s r = false :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.invalid_false hr hs hg r

theorem unsupported_check_of_supported {s : Bytes} {db : Database} (hr : HeaderAt s db.header)
    (hs : PhysicalSupported db) (hg : db.header.GeometryValid s.length) {r : File.Unsupported}
    (hu : File.Unsupported.check s r = true) :
    r = .reservedZone ∨ r = .partialPage ∨ r = .pageLimit :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.unsupported_cases hr hs hg hu

theorem verdict_ne_invalid_of_check_pass {s : Bytes} {db : Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} (hr : Realizes s db)
    (h : check profile policy interp db = .pass) (r : File.Invalid) :
    File.verdict s ≠ .invalid r :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.verdict_ne_invalid_of_pass hr h r

theorem verdict_unsupported_of_check_pass {s : Bytes} {db : Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} (hr : Realizes s db)
    (h : check profile policy interp db = .pass) {r : File.Unsupported}
    (hv : File.verdict s = .unsupported r) :
    r = .reservedZone ∨ r = .partialPage ∨ r = .pageLimit :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.verdict_unsupported_of_pass hr h hv

theorem parse?_of_check_pass_exact {s : Bytes} {db : Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} (hr : Realizes s db)
    (h : check profile policy interp db = .pass) (ht : policy.trailing = .exact)
    (hz : File.reservedZoneZero s = true) :
    ∃ image, File.parse? s = some image ∧ image.pageCount = db.pages.length :=
  Proofs.Formats.Sqlite.Integrity.FileHeader.parse?_of_pass_exact hr h ht hz

end Silmaril.Formats.Sqlite.Integrity
