module

public import Silmaril.Machine.HDD.Thms

/-! # A small path-indexed view over HDD files

This prototype keeps the source identity and path census at the filesystem boundary. A
file entry is an existing `HDD.File`, so byte reads use the sparse HDD reader and its
exact EOF and zero-padding semantics. The path index is deliberately a plain ordered
list. Generated stores can name one file value per tracked source file and one root
value without introducing a second tree or a typeclass layer.
-/

@[expose] public section

namespace Silmaril.Machine.HDD.FilesystemPrototype

open Silmaril.Machine.HDD

abbrev Component := String
abbrev Path := List Component

structure SourceIdentity where
  fossilId : String
  manifestSha256 : String
  trackedFileCount : Nat
  trackedBytes : Nat
  selectedFileCount : Nat
  selectedBytes : Nat
  deriving Repr, DecidableEq

structure Entry (pageLog : Nat) where
  path : Path
  file : File pageLog

structure Root (pageLog : Nat) where
  source : SourceIdentity
  entries : List (Entry pageLog)

namespace Path

def literal (parts : List String) : Path := parts

def isPrefix : Path → Path → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefix as bs

def dropPrefix : Path → Path → Option Path
  | [], path => some path
  | _ :: _, [] => none
  | a :: as, b :: bs => if a == b then dropPrefix as bs else none

end Path

namespace Root

variable {pageLog : Nat}

def lookupEntries? : List (Entry pageLog) → Path → Option (File pageLog)
  | [], _ => none
  | entry :: rest, path => if entry.path == path then some entry.file else lookupEntries? rest path

def lookup? (root : Root pageLog) (path : Path) : Option (File pageLog) :=
  lookupEntries? root.entries path

def subtree (root : Root pageLog) (pre : Path) : List (Path × File pageLog) :=
  root.entries.filterMap fun entry =>
    (Path.dropPrefix pre entry.path).map fun suffix => (suffix, entry.file)

def fileSlice? (root : Root pageLog) (path : Path) (off count : Nat) : Option KBytes :=
  (root.lookup? path).map fun file => file.readRange off count

def lookupLiteral? (root : Root pageLog) (parts : List String) : Option (File pageLog) :=
  root.lookup? (Path.literal parts)

def fileSliceLiteral? (root : Root pageLog) (parts : List String) (off count : Nat) : Option KBytes :=
  root.fileSlice? (Path.literal parts) off count

end Root

end Silmaril.Machine.HDD.FilesystemPrototype
