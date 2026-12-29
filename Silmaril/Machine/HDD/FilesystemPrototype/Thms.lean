module

public import Silmaril.Machine.HDD.FilesystemPrototype.Defs

/-! # Compact path and slice laws for the filesystem prototype -/

@[expose] public section

namespace Silmaril.Machine.HDD.FilesystemPrototype

open Silmaril.Machine.HDD

namespace Path

theorem dropPrefix_self (path : Path) : Path.dropPrefix path path = some [] := by
  induction path with
  | nil => rfl
  | cons head tail ih => simp [dropPrefix, ih]

theorem dropPrefix_append (pre suffix : Path) :
    Path.dropPrefix pre (pre ++ suffix) = some suffix := by
  induction pre with
  | nil => rfl
  | cons head tail ih => simp [dropPrefix, ih]

end Path

namespace Root

variable {pageLog : Nat}

theorem lookupEntries?_cons_hit (entry : Entry pageLog) (rest : List (Entry pageLog)) :
    lookupEntries? (entry :: rest) entry.path = some entry.file := by
  simp [lookupEntries?]

theorem fileSlice?_some (root : Root pageLog) (path : Path) (file : File pageLog)
    (hit : root.lookup? path = some file) (off count : Nat) :
    root.fileSlice? path off count = some (file.readRange off count) := by
  simp [fileSlice?, hit]

end Root

end Silmaril.Machine.HDD.FilesystemPrototype
