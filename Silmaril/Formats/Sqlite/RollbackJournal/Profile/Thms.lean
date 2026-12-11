module

public import Silmaril.Formats.Sqlite.RollbackJournal.Profile.Defs
public import Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Thms
public import Silmaril.Prelude.Recognizer.Thms
import Silmaril.Proofs.Formats.Sqlite.RollbackJournal.Profile.Coverage

/-! # Full-page coverage as a subprofile of complete rollback journals -/

public section
namespace Silmaril.Formats.Sqlite.RollbackJournal

theorem Valid.hasCount_iff {b : ByteArray} {j : Journal} (v : Valid b j) {n : Nat}
    (size : j.originalSize? = some n) :
    PageRead.HasCount j.pageRead n ↔ j.records.length = n :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.Profile.count_iff v size

theorem recognizeDense?_iff (maxBytes : Nat) (b : ByteArray) (j : Journal) :
    recognizeDense? maxBytes b = some j ↔ b.size ≤ maxBytes ∧ Dense b j :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.Profile.recognize_dense_iff maxBytes b j

theorem functionalOn (domain : ByteArray → Prop) : Recognizer.FunctionalOn domain Valid :=
  fun _ _ _ _ v w => v.unique w

theorem recognize?_graph (n : Nat) :
    Recognizer.graph (recognize? n) = Recognizer.restrict (fun b => b.size ≤ n) Valid := by
  funext b j; exact propext (recognize?_iff n b j)

theorem recognizeDense?_graph (n : Nat) :
    Recognizer.graph (recognizeDense? n) = (denseProfile.restrict (fun b => b.size ≤ n)).val := by
  funext b j; exact propext (recognizeDense?_iff n b j)

/-- Project a bounded recognition result without losing its dense-coverage obligation. -/
theorem recognizeDense?_pageRead (n : Nat) :
    Recognizer.graph (fun b => (recognizeDense? n b).map Journal.pageRead) =
      ((denseProfile.restrict (fun b => b.size ≤ n)).project Journal.pageRead).val := by
  rw [← Recognizer.project_graph, recognizeDense?_graph]; rfl

end Silmaril.Formats.Sqlite.RollbackJournal
