module

public import Silmaril.Apps.Sqlar.OneDir

/-! Proper parents in the existing install phases. No executable guard or
alternate traversal is introduced here. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.Parents
open Formats.Sqlite.Sqlar OneDir

/-- Relate the legacy component splitter to literal slash prefixes. -/
def Spelling (k : String) : Prop :=
  let parts := k.splitOn "/"
  parts ≠ [] ∧ String.intercalate "/" parts = k ∧ ∀ c ∈ parts, '/' ∉ c.toList

def Regular (ms : Archive) : Prop :=
  ∀ m ∈ ms, Spelling m.name ∧ (m.content = .directory ∨ ∃ b, m.content = .file b)

/-- The sidecar check is made on top components, including implicit ones.
The host supplies the basename of the archive. -/
def sidecars (basename : String) : List String :=
  [basename ++ "-wal", basename ++ "-shm", basename ++ "-journal"]

/-- Facts about OneDir.phases derived from a live plan and its initial cache. -/
structure Layout (old : Cache) (ms : Archive) (l : Phases) : Prop where
  cached : ∀ m ∈ ms, ∃ packed, old m.name = some ⟨m.row.mode, m.row.mtime, m.content, packed⟩
  top : ∀ k, k ∈ l.top ↔ footprint ms k ∧ '/' ∉ k.toList
  files : l.files = (ms.filter Member.isFile).map Member.name
  mkdir : ∀ k, k ∈ l.mkdir ↔ footprint ms k ∧ k ∉ l.files
  finalize : ∀ k, k ∈ l.finalize ↔ ∃ m ∈ ms, m.name = k ∧ m.content = .directory
  once : l.mkdir.Nodup ∧ l.files.Nodup ∧ l.finalize.Nodup

end Silmaril.Apps.Sqlar.Parents
