module
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs
public import Silmaril.Formats.Sqlite.Integrity.Check.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Layout

/-! # A file has at most one realizing database

So a verdict on any database that realizes a file is the verdict on every
database that does: an untrusted decoder's output, once checked against
`Realizes`, fixes the verdict for the file. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity

theorem HeaderAt.unique {file : Bytes} {a b : Header} (ha : HeaderAt file a)
    (hb : HeaderAt file b) : a = b :=
  Proofs.Formats.Sqlite.Integrity.headerAt_unique ha hb

theorem LeafAt.unique {page : File.View} {usableSize number : Nat} {a b : Leaf}
    (ha : LeafAt page usableSize number a) (hb : LeafAt page usableSize number b) : a = b :=
  Proofs.Formats.Sqlite.Integrity.leafAt_unique ha hb

theorem PageAt.unique {file : Bytes} {header : Header} {number : Nat} {a b : Page}
    (ha : PageAt file header number a) (hb : PageAt file header number b) : a = b :=
  Proofs.Formats.Sqlite.Integrity.pageAt_unique ha hb

theorem Realizes.unique {file : Bytes} {a b : Database} (ha : Realizes file a)
    (hb : Realizes file b) : a = b :=
  Proofs.Formats.Sqlite.Integrity.realizes_unique ha hb

/-- A checked file verdict is the check's verdict on every database the file
realizes, and there is one. -/
theorem checkFile_checked {decode : Bytes → Option Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} {file : Bytes} {verdict : Verdict}
    (h : checkFile decode profile policy interp file = .checked verdict) :
    (∃ db, Realizes file db) ∧
      ∀ db, Realizes file db → check profile policy interp db = verdict :=
  Proofs.Formats.Sqlite.Integrity.checkFile_checked h

/-- A file passes when the database it denotes meets the profile. -/
theorem checkFile_pass {decode : Bytes → Option Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} {file : Bytes}
    (h : checkFile decode profile policy interp file = .checked .pass) :
    ∃ db, Realizes file db ∧ ∀ db, Realizes file db → profile.Spec policy interp db :=
  have ⟨⟨db, realizes⟩, all⟩ := checkFile_checked h
  ⟨db, realizes, fun db r => (check_pass_iff profile policy interp db).mp (all db r)⟩

end Silmaril.Formats.Sqlite.Integrity
